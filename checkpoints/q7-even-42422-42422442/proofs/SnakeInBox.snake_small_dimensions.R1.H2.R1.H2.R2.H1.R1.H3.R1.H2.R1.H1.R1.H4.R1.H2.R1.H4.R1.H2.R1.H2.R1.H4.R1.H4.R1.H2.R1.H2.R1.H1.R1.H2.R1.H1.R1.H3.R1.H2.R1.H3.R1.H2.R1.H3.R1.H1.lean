import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s32133 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008895936393117712) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 8855337958876459368472) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 16845684774) (lf 128106595147973) (lf 128106595147973)) (node (lf 9298240007367613317292) (lf 9002758795676143108132) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 900799099506311300) (lf 1080959579020197934) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864341) (lf 954873077803057182) (lf 64325255864341) (lf 64325255864341)) (node (lf 12470512450370236071954) (lf 666607517010395144) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 9298262528114529304756) (lf 108863999754296) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12013723795) (lf 1080987066810892384) (lf 12013723795) (lf 12013723795)) (node (lf 466997) (lf 8265096203806836424750) (lf 466997) (lf 466997)) (node (lf 9224371956932425629850) (lf 91268860657676) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260681) (lf 1062950674377605176) (lf 3260681) (lf 3260681))) (node (node (lf 253977) (lf 900799095546380304) (lf 253977) (lf 253977)) (node (lf 1441187619047702584) (lf 1080973869248528456) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 9003056021156922195982) (lf 15906676901) (lf 15906676901)) (node (lf 3211601) (lf 9003083092232709718120) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 1008913529116033048) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 9298239960631389061144) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 15838961772) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957436235950) (lf 7305793448880598712356) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 42334217707533) (lf 1008906378532012067) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936804533563976614036) (lf 1080987063388209182) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610133) (lf 8560036922513145774088) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852597305) (lf 13288276038) (lf 7852597305) (lf 7852597305))) (node (node (lf 117110136283269) (lf 684626313432203280) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371881738282) (lf 9298059832039456702516) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16980353237) (lf 828739303156154380) (lf 16980353237) (lf 16980353237)) (node (lf 3424553) (lf 9003083065844430651448) (lf 3424553) (lf 3424553))) (node (node (lf 1368227) (lf 783709901133430808) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 1008922871206674510) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 107762072190996) (lf 16577781959) (lf 16577781959)) (lf 3539291))) (node (node (node (lf 13221798021) (lf 109964249595934) (lf 13221798021) (lf 13221798021)) (node (lf 96218744414351) (lf 918829986595848222) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097415308) (lf 1044942876092203076) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1153054011731837160) (lf 1153056755543883812) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 43433863553039) (lf 1008913531800387648) (lf 43433863553039) (lf 43433863553039)) (node (lf 101717107957927) (lf 7527172396562072010796) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254830104774) (lf 8707691939896383438856) (lf 135254830104774) (lf 135254830104774)) (node (lf 14020088509751603462204) (lf 16509747288) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12282159239) (lf 1134986279256309776) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 8265042165009354391606) (lf 1548349) (lf 1548349)) (node (lf 140752589668572) (lf 140746884317196) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359031) (lf 8707908145663846449220) (lf 3359031) (lf 3359031))) (node (node (lf 3691307015) (lf 7822194189957278826520) (lf 3691307015) (lf 3691307015)) (node (lf 8412634141899923931268) (lf 137997836746760) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040960235) (lf 8560172037099036901396) (lf 16040960235) (lf 16040960235)) (lf 3457393))) (node (node (node (lf 11208351879) (lf 783720904101576748) (lf 11208351879) (lf 11208351879)) (node (lf 7717969971) (lf 900819985864507422) (lf 7717969971) (lf 7717969971)) (node (lf 62128917192783) (lf 138005084799064) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566549) (lf 9076626837863919976486) (lf 8389566549) (lf 8389566549))) (node (node (lf 1140957193) (lf 1080976068271767619) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 7084369475098456277038) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 1098953083654438920) (lf 778315) (lf 778315)) (node (lf 141303419248833) (lf 7305793459875714990136) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 84122774184073) (lf 7527082309176361648144) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091053) (lf 9298059838636526469184) (lf 16980091053) (lf 16980091053)) (node (lf 1925315) (lf 134149948997646) (lf 1925315) (lf 1925315)) (node (lf 3227973) (lf 134148203937872) (lf 3227973) (lf 3227973))) (node (node (lf 7046750217) (lf 8855247886883911794712) (lf 7046750217) (lf 7046750217)) (node (lf 48933703852103) (lf 698140415546802196) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507057873069) (lf 1153011674626949142) (lf 132507057873069) (lf 132507057873069)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 83567380250648) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 8265060162915189489688) (lf 1417261) (lf 1417261)) (node (lf 127556839325892) (lf 12349300792) (lf 127556839325892) (lf 127556839325892)) (node (lf 7584210991) (lf 11006509092) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 900818892459933748) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593222676) (lf 112155421147166) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1990867) (lf 675614716802023432) (lf 1990867) (lf 1990867)) (node (lf 974951) (lf 129754720993336) (lf 974951) (lf 974951))) (node (node (lf 3556941843) (lf 1135030262339436640) (lf 3556941843) (lf 3556941843)) (node (lf 106115288719541) (lf 8264961099116549947444) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389402717) (lf 9076545758776975998988) (lf 8389402717) (lf 8389402717)) (node (lf 3211543) (lf 1044936275599753272) (lf 3211543) (lf 3211543))) (node (node (lf 2080579601) (lf 8265060158517142978576) (lf 2080579601) (lf 2080579601)) (node (lf 1153027620231151800) (lf 9298113886230101524552) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 8707538824106122330132) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391829) (lf 1153056760107286632) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 94562496643102) (lf 4630618117) (lf 4630618117)) (node (lf 1062944631225090188) (lf 864785690750451742) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947140) (lf 16375832692) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856946257) (lf 891802892078989348) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 95117487743109) (lf 1080963977066709046) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857884217955877012) (lf 8264925065921484406828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 107761266884616) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693418338862825528) (lf 17181491270) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 954862087049461892) (lf 9297843639466133225488) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548443) (lf 1008905279020580916) (lf 1548443) (lf 1548443)) (node (lf 6510338127) (lf 9002839847275296391180) (lf 6510338127) (lf 6510338127)) (node (lf 3440941) (lf 891820484265033796) (lf 3440941) (lf 3440941))) (node (node (lf 3557138469) (lf 900803493189894168) (lf 3557138469) (lf 3557138469)) (node (lf 97926681115943860034904130) (lf 9298167936022699835476) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7584161865) (lf 129752305074196) (lf 7584161865) (lf 7584161865)) (lf 3440993))) (node (node (node (lf 2617319431) (lf 5235040286) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 1080959575597105182) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806735) (lf 138001997561926) (lf 61028331806735) (lf 61028331806735)) (node (lf 140753663541480) (lf 11140726822) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 96216999387271) (lf 1135012667535679552) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015777091735) (lf 8855337969871575646252) (lf 105015777091735) (lf 105015777091735)) (node (lf 135254830006422) (lf 8560172030501967134728) (lf 135254830006422) (lf 135254830006422)) (node (lf 9445872513900345131196) (lf 134155988795496) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 13745439023113) (lf 7527046280379342618640) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389140541) (lf 8265060179407863906358) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 9003074034455920082956) (lf 843877) (lf 843877)) (node (lf 3391803) (lf 1153051260133146692) (lf 3391803) (lf 3391803))) (node (node (lf 127005338427527) (lf 7084333434206809341976) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027736546106405347394) (lf 1130537656016338952) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 9224444023324234301610) (lf 81369766690836) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424633))) (node (node (node (lf 13356032135) (lf 900814494413422636) (lf 13356032135) (lf 13356032135)) (node (lf 16308936883) (lf 1008906378532012062) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418185) (lf 1130537662458789992) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727329169461) (lf 8560181054193896308774) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 79724190736521) (lf 123151745400899) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 864786791201767470) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 5534689831825006821388) (lf 1810635) (lf 1810635)) (node (lf 1157563658807279808) (lf 8707746009480191049784) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 828746454143238280) (lf 7084369458605781860368) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592287) (lf 9298077853035035983936) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 828740402667782158) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227975) (lf 1108013059601662032) (lf 3227975) (lf 3227975))) (node (node (lf 7046897673) (lf 8264961083723387158552) (lf 7046897673) (lf 7046897673)) (node (lf 48933166964745) (lf 1098963531162615828) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057823917) (lf 17181098006) (lf 132507057823917) (lf 132507057823917)) (lf 3473791)))) (node (node (node (node (lf 1335431) (lf 810737553325326360) (lf 1335431) (lf 1335431)) (node (lf 11068532857727317475340) (lf 1008889885857792024) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 127556839325832) (lf 13288824902) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449927727) (lf 130852890460196) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 1008905283517022260) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447589) (lf 1135019264605519902) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610195) (lf 90169080578056) (lf 64327403610195) (lf 64327403610195)) (node (lf 135805928259766) (lf 17181376568) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 3556941829) (lf 1135039055815114819) (lf 3556941829) (lf 3556941829)) (node (lf 105565532897460) (lf 8265006135112823734324) (lf 105565532897460) (lf 105565532897460)) (node (lf 761941) (lf 9395896332) (lf 761941) (lf 761941)) (node (lf 3440925) (lf 140749837107256) (lf 3440925) (lf 3440925))) (node (node (lf 204817) (lf 1134986279256702992) (lf 204817) (lf 204817)) (node (lf 140750441906360) (lf 1008918473160114252) (lf 140750441906360) (lf 140750441906360)) (node (lf 6912794663) (lf 738671708655091732) (lf 6912794663) (lf 6912794663)) (lf 3211609))) (node (node (node (lf 10000343173) (lf 98960543219742) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810471) (lf 954857684640038942) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629957) (lf 2097307) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657386792662171752) (lf 1098968476817227812) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 774698310208405636) (lf 918839882200670272) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 30239992635415) (lf 7822230229749414133804) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470204565) (lf 127552476479496) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072827) (lf 15972810832) (lf 2072827) (lf 2072827))) (node (node (lf 10256524826167014998022) (lf 819734300642754576) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1564827) (lf 8855446060660679245876) (lf 1564827) (lf 1564827)) (node (lf 6375989279) (lf 8560181039900245147660) (lf 6375989279) (lf 6375989279)) (node (lf 3522863) (lf 107758045757508) (lf 3522863) (lf 3522863))) (node (node (lf 810742502000967812) (lf 1008889885857398808) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377215173) (lf 698140414741495816) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789404873) (lf 828743700665794580) (lf 132506789404873) (lf 132506789404873)) (lf 3539297))) (node (node (node (lf 2617434119) (lf 123151745310750) (lf 2617434119) (lf 2617434119)) (node (lf 1071952929991475342) (lf 900818886352863262) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644900102929465358) (lf 1130534361642156102) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 130853024677926) (lf 16443662515) (lf 16443662515))) (node (node (lf 95667176464518) (lf 1008916280780783688) (lf 95667176464518) (lf 95667176464518)) (node (lf 135802102669463) (lf 9298077842039919706156) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972287513) (lf 891787498916200456) (lf 48933972287513) (lf 48933972287513)) (node (lf 210014640652382) (lf 134156257230956) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 48929945346057) (lf 7084333429808762830864) (lf 48929945346057) (lf 48929945346057)) (node (lf 499757) (lf 8265096208204882935862) (lf 499757) (lf 499757)) (node (lf 1990885) (lf 90169483231246) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 1098987168514834502) (lf 3350935) (lf 3350935))) (node (node (lf 1035923583015338118) (lf 8855220865286147522584) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503794375) (lf 140754333827084) (lf 15503794375) (lf 15503794375)) (node (lf 68727060930637) (lf 1098959680724205588) (lf 68727060930637) (lf 68727060930637)) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 1008913530458210348) (lf 84122371432583) (lf 84122371432583)) (node (lf 8929043885775664726162) (lf 918839882200645662) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192777) (lf 630578720528236552) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104664461525) (lf 1044926379995103270) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731948684) (lf 138546787237955) (lf 9731948684) (lf 9731948684)) (node (lf 3825655861) (lf 8265042160611307880494) (lf 3825655861) (lf 3825655861)) (node (lf 1827019) (lf 8559955859918876213260) (lf 1827019) (lf 1827019)) (node (lf 3326211) (lf 1153029269094957112) (lf 3326211) (lf 3326211))) (node (node (lf 101165338640520) (lf 8855256889685120040976) (lf 101165338640520) (lf 101165338640520)) (node (lf 516151) (lf 9298113881832055013440) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 7305793436785970806798) (lf 7852564549) (lf 7852564549)) (node (lf 3391821) (lf 1099005860212703320) (lf 3391821) (lf 3391821))) (node (node (lf 1333122668064702472) (lf 864774696573861912) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 44535120437257) (lf 85222218137622) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127590605) (lf 8560181045397803286550) (lf 139104127590605) (lf 139104127590605)) (lf 89619861585936)))) (node (node (node (node (lf 1335443) (lf 954852741401444376) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 8855392002071987912728) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 1269848) (lf 13758980235) (lf 13758980235)) (node (lf 131957436268774) (lf 828752497295687716) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1155085) (lf 1135006073083625524) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 138546787237918) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158293) (lf 9002749773083725561864) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986815065) (lf 127556503011396) (lf 7986815065) (lf 7986815065))) (node (node (lf 117110136283283) (lf 6715299469142098378768) (lf 117110136283283) (lf 117110136283283)) (node (lf 499755) (lf 900818886755680308) (lf 499755) (lf 499755)) (node (lf 15101305045) (lf 130851279847436) (lf 15101305045) (lf 15101305045)) (node (lf 3359007) (lf 9076843020541638803512) (lf 3359007) (lf 3359007))) (node (node (lf 794641) (lf 8855446040869469945872) (lf 794641) (lf 794641)) (node (lf 680003) (lf 8855392030659290234956) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 1153011674492731412) (lf 15638257831) (lf 15638257831)) (lf 3391835))) (node (node (node (lf 11074117765) (lf 105564055535646) (lf 11074117765) (lf 11074117765)) (node (lf 11142328842320922066958) (lf 810743593928343582) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 990904631520952460) (lf 1130538758749208632) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192107241) (lf 9076843009546522525732) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 918828891648401540) (lf 954868679756505152) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93696104730989123407855654) (lf 8264961094718503436332) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098995421161226388) (lf 17180983304) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1711436585663037532) (lf 15570108504) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 100615582834823) (lf 79170071937040) (lf 100615582834823) (lf 100615582834823)) (node (lf 1400987) (lf 864791189248278582) (lf 1400987) (lf 1400987)) (node (lf 6510288977) (lf 1044912086343942156) (lf 6510288977) (lf 6510288977)) (node (lf 3424565) (lf 140750642348100) (lf 3424565) (lf 3424565))) (node (node (lf 8412526040113556504708) (lf 7084324427007554584600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 16845438984) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080992019110461640) (lf 9002839851673342902292) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342691))) (node (node (node (lf 10134560903) (lf 131948912074782) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 1008905279020367902) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 138005219033168) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056519836713138) (lf 828753596270444582) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361898509) (lf 112163272900684) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505322663) (lf 9298113870836938735660) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973286937) (lf 1098953083654373384) (lf 5973286937) (lf 5973286937)) (node (lf 1720439936224313406) (lf 135255903092846) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 48929945329673) (lf 8855220860888101011472) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559213) (lf 900825483825446976) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 8781397854696597929998) (lf 1990887) (lf 1990887)) (node (lf 3522881) (lf 1098987168514900038) (lf 3522881) (lf 3522881))) (node (node (lf 2617548809) (lf 7527082313574408159256) (lf 2617548809) (lf 2617548809)) (node (lf 44535120453701) (lf 1130512367651176462) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930162339885) (lf 9076897043945958047764) (lf 59930162339885) (lf 59930162339885)) (lf 3441021))) (node (node (node (lf 110510650499205) (lf 954858789453594670) (lf 110510650499205) (lf 110510650499205)) (node (lf 29140480991253) (lf 1080969471201902622) (lf 29140480991253) (lf 29140480991253)) (node (lf 101553901283135817486237712) (lf 78074452492296) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1135041812513980628) (lf 1153052357631524902) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3422740499) (lf 1080980466318344259) (lf 3422740499) (lf 3422740499)) (node (lf 3825655833) (lf 8855355985369596788782) (lf 3825655833) (lf 3825655833)) (node (lf 2056403) (lf 90169349013516) (lf 2056403) (lf 2056403)) (node (lf 3547567) (lf 9002902921859335503928) (lf 3547567) (lf 3547567))) (node (node (lf 172045) (lf 7822284257551779889168) (lf 172045) (lf 172045)) (node (lf 12953575607) (lf 7822338331533634011208) (lf 12953575607) (lf 12953575607)) (node (lf 15638241477) (lf 8560181040999756775438) (lf 15638241477) (lf 15638241477)) (node (lf 3408207) (lf 140753326932056) (lf 3408207) (lf 3408207))) (node (node (lf 7181017131) (lf 7527172385566955733016) (lf 7181017131) (lf 7181017131)) (node (lf 57730333810761) (lf 16845668388) (lf 57730333810761) (lf 57730333810761)) (node (lf 9298240007368016167084) (lf 91270471270436) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 810737552788455440))))) (node (node (node (node (node (lf 1106053) (lf 1008913528579162128) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 9298059816646293913624) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 1130512369261789222) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 101166076067876) (lf 1957999) (lf 1957999))) (node (node (lf 900803497552822404) (lf 1135002774548742190) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93089501971846011145191444) (lf 1008916274136809502) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1745107) (lf 666607517547266056) (lf 1745107) (lf 1745107)) (node (lf 1135041811574325428) (lf 12348686392) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14161207443) (lf 1080987063388209219) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 8855446057362144362542) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 747674509863337996) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 1071957873766563896) (lf 3326217) (lf 3326217))) (node (node (lf 253969) (lf 8265042144118633463824) (lf 253969) (lf 253969)) (node (lf 141300197744825) (lf 1135017065582280776) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547845) (lf 1153052356020912142) (lf 16443547845) (lf 16443547845)) (node (lf 3244369) (lf 1153052362060709992) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 1080953530968047640) (lf 1409359877) (lf 1409359877)) (node (lf 130304812884109) (lf 783720896249823262) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 16846258284) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 8560172045895129923620) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5167751181) (lf 1008906383028650038) (lf 5167751181) (lf 5167751181)) (node (lf 9002857885867424759972) (lf 1135030259721961502) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 8707610875103090622472) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852466233) (lf 127556637229126) (lf 7852466233) (lf 7852466233))) (node (node (lf 810731505810817156) (lf 7822104113566684741648) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564861) (lf 8265060178308352278580) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 8560117989505461846028) (lf 16980353229) (lf 16980353229)) (node (lf 3457321) (lf 9076897063737167347768) (lf 3457321) (lf 3457321))) (node (node (lf 1400995) (lf 810731499300306968) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 1080980466318344270) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 9932767252) (lf 16577781927) (lf 16577781927)) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 112161125400606) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403384971431) (lf 95662746484766) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523139655) (lf 1130531062973005892) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731837160) (lf 101166210285606) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 43433863667727) (lf 1080969474624847936) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107957911) (lf 900814488709169196) (lf 101717107957911) (lf 101717107957911)) (node (lf 122059885166742) (lf 7305793433487435923464) (lf 122059885166742) (lf 122059885166742)) (node (lf 141304224719085) (lf 2097240) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 819738705199775878) (lf 6641602564839673528336) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362575925) (lf 8855337975369133785142) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668572) (lf 9003056020057410568204) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408183) (lf 9003056050843736145988) (lf 3408183) (lf 3408183))) (node (node (lf 6912663591) (lf 8264916047727113371672) (lf 6912663591) (lf 6912663591)) (node (lf 8412670170696942895236) (lf 137997836812296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726059) (lf 9002893894868871446548) (lf 15906726059) (lf 15906726059)) (lf 3482023))) (node (node (node (lf 13355835527) (lf 810742501865848876) (lf 13355835527) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 918834384642424862) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412305) (lf 138005219033176) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389566517) (lf 7305793449980110340134) (lf 8389566517) (lf 8389566517))) (node (node (lf 44531361882121) (lf 1135019264605519939) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076626847213796245654) (lf 8264961095818015064110) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154291384394) (lf 8707908112678497615880) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 141304157569248) (lf 882806687403638840) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 101715094462613) (lf 7822230214356251344912) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 918839882334961728) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 135249460641806) (lf 1925283) (lf 1925283)) (node (lf 3260741) (lf 135247849783376) (lf 3260741) (lf 3260741))) (node (node (lf 3825508361) (lf 9297969744653746339864) (lf 3825508361) (lf 3825508361)) (node (lf 57729796874311) (lf 10403086356) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127639757) (lf 127553416003606) (lf 139104127639757) (lf 139104127639757)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 107212584501272) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 8855355973274968883224) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514207752328) (lf 16845832248) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129856700463) (lf 11006574628) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9597722763) (lf 918833290969448500) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740197) (lf 954875276826345502) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728659) (lf 8707538817509052563464) (lf 1728659) (lf 1728659)) (node (lf 974903) (lf 130854232637496) (lf 974903) (lf 974903))) (node (node (lf 5704425491) (lf 1135030259721961539) (lf 5704425491) (lf 5704425491)) (node (lf 101717107974297) (lf 8855256909476329340980) (lf 101717107974297) (lf 101717107974297)) (node (lf 794717) (lf 101164465455116) (lf 794717) (lf 794717)) (node (lf 3277079) (lf 1062950674377670712) (lf 3277079) (lf 3277079))) (node (node (lf 6509813785) (lf 8855355968876922372112) (lf 6509813785) (lf 6509813785)) (node (lf 1153027620231151800) (lf 8855446071655795523656) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 9002686729286012026900) (lf 7047274567) (lf 7047274567)) (node (lf 3424597) (lf 1153055660864077932) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630683653) (lf 95668450738206) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763674252) (lf 900814488306286622) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344237589254090412032012) (lf 16846323828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856913489) (lf 8560181053094384680996) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112709673787525) (lf 1135007172595253302) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002857885867424645268) (lf 7379508371979579588652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400518164) (lf 108860778528776) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693418338862694456) (lf 720976) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 954862087250813060) (lf 774698303697960976) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2056381) (lf 1135006070466002996) (lf 2056381) (lf 2056381)) (node (lf 794719) (lf 9076626823570268815372) (lf 794719) (lf 794719)) (node (lf 3457325) (lf 8560181070686570725444) (lf 3457325) (lf 3457325))) (node (node (lf 6778363941) (lf 918817891967811608) (lf 6778363941) (lf 6778363941)) (node (lf 97926681079912863791333380) (lf 9298239993616737894484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 925801) (lf 130851816718356) (lf 925801) (lf 925801)) (lf 3473761))) (node (node (node (lf 4764803079) (lf 116559171977246) (lf 4764803079) (lf 4764803079)) (node (lf 131404458745999) (lf 1135002771930857502) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197523471) (lf 1044943975603830854) (lf 61028197523471) (lf 61028197523471)) (node (lf 140753663525096) (lf 11140792358) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 783705509597364358) (lf 109956397858883) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802505339063) (lf 9298059827641410191404) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568218308758) (lf 9002893888271801679880) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 9445872513900345000124) (lf 135255500439656) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 48929945346069) (lf 8264916043329066860560) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094074925) (lf 8855355989767643299894) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 9076897039547911536652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440955) (lf 1153056757691367492) (lf 3440955) (lf 3440955))) (node (node (lf 127005875298439) (lf 7379481339386699038744) (lf 127005875298439) (lf 127005875298439)) (node (lf 12027628456416746422278) (lf 10403020812) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1941613) (lf 1044916484390387732) (lf 1941613) (lf 1941613)) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 918828892922937388) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12282388627) (lf 1080963973643681822) (lf 12282388627) (lf 12282388627)) (node (lf 44535388905489) (lf 1130537662727225452) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104664576213) (lf 1044926379995037734) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 79724123619464) (lf 123158389325902) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558581) (lf 8265006131814288850990) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 6051198665889813790732) (lf 2056413) (lf 2056413)) (node (lf 141303352131776) (lf 8781532985775163473976) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 84122707067016) (lf 7527091316375616405520) (lf 84122707067016) (lf 84122707067016)) (node (lf 532543) (lf 1008911876090347584) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 8560117990604973473806) (lf 7047258181) (lf 7047258181)) (node (lf 3260743) (lf 140753058463824) (lf 3260743) (lf 3260743))) (node (node (lf 1333122668064718884) (lf 8855256894083166552088) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 57729259986953) (lf 1130537656821645332) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091597) (lf 828744800177422358) (lf 139104396091597) (lf 139104396091597)) (lf 3506559)))) (node (node (node (node (lf 1597575) (lf 819744752580083736) (lf 1597575) (lf 1597575)) (node (lf 11068532865973856059404) (lf 1080947480969461784) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 127556839309448) (lf 16845946950) (lf 127556839309448) (lf 127556839309448)) (node (lf 7449731119) (lf 134151425392676) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 1008905279020490804) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447573) (lf 116553870327838) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972369429) (lf 6789140484234552836104) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986913385) (lf 108864805060676) (lf 7986913385) (lf 7986913385))) (node (node (lf 5704687637) (lf 684626310210977808) (lf 5704687637) (lf 5704687637)) (node (lf 101717040857240) (lf 8855301945472603127860) (lf 101717040857240) (lf 101717040857240)) (node (lf 8389369933) (lf 9395961868) (lf 8389369933) (lf 8389369933)) (node (lf 3473693) (lf 8707908139066776682552) (lf 3473693) (lf 3473693))) (node (node (lf 532505) (lf 8265096187314162008080) (lf 532505) (lf 532505)) (node (lf 565315) (lf 1080976068271784012) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 8560027921910960783380) (lf 16040927463) (lf 16040927463)) (lf 3277145))) (node (node (node (lf 11074084997) (lf 100066497314846) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 1008900880973791262) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 2097403) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792662171728) (lf 140748494929956) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 918813498284261508) (lf 105564055650368) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424633258023) (lf 8264952087519248678956) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269653364932) (lf 129751499767816) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056435) (lf 16375513168) (lf 2056435) (lf 2056435))) (node (node (lf 10256632912558071889926) (lf 864770297587548176) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 2056383) (lf 9298167918430513791028) (lf 2056383) (lf 2056383)) (node (lf 778271) (lf 76971720179724) (lf 778271) (lf 778271)) (node (lf 3277107) (lf 1044942872669454404) (lf 3277107) (lf 3277107))) (node (node (lf 1026919682631049378) (lf 1080947480969068568) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111478853765) (lf 738675560167014408) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789388489) (lf 828743701202665492) (lf 132506789388489) (lf 132506789388489)) (lf 3195235))) (node (node (node (lf 4764917767) (lf 123158389325854) (lf 4764917767) (lf 4764917767)) (node (lf 1071961176664260750) (lf 918833285130780702) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100949364644899552838074382) (lf 16845045840) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880275) (lf 134151559610406) (lf 16577880275) (lf 16577880275))) (node (node (lf 95667109314694) (lf 1080973869248479299) (lf 95667109314694) (lf 95667109314694)) (node (lf 100617327796375) (lf 1008900880974069804) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385241) (lf 1153030365385375752) (lf 5973385241) (lf 5973385241)) (node (lf 210014640652350) (lf 135255768875116) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1677893641) (lf 7379481334988652527632) (lf 1677893641) (lf 1677893641)) (node (lf 8389107757) (lf 8855446061760190873654) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 9002749776382260445198) (lf 1876163) (lf 1876163)) (node (lf 3375425) (lf 1107994367903793222) (lf 3375425) (lf 3375425))) (node (node (lf 1035927981061849222) (lf 9297942723055982067736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512007) (lf 10403037198) (lf 13490512007) (lf 13490512007)) (node (lf 68727060930605) (lf 8707908119275567382548) (lf 68727060930605) (lf 68727060930605)) (lf 3375485))) (node (node (node (lf 110510650499207) (lf 1135001675037114412) (lf 110510650499207) (lf 110510650499207)) (node (lf 1482805) (lf 105558351282206) (lf 1482805) (lf 1482805)) (node (lf 62127843385361) (lf 8559919828922833928200) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104664461493) (lf 8707908129171172032550) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731948680) (lf 1008922875703066708) (lf 9731948680) (lf 9731948680)) (node (lf 4362543159) (lf 8855337970971087274030) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 9002677717688710758412) (lf 2056415) (lf 2056415)) (node (lf 3449251) (lf 891813886658396216) (lf 3449251) (lf 3449251))) (node (node (lf 101165338624136) (lf 7379562399781945344016) (lf 101165338624136) (lf 101165338624136)) (node (lf 4228243487) (lf 8855446067257749012544) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 882783598196326414) (lf 6778560549) (lf 6778560549)) (node (lf 3457357) (lf 1108013059601662040) (lf 3457357) (lf 3457357))) (node (node (lf 1400875) (lf 7822284261949826400280) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 85222218203158) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127590573) (lf 82469278318614) (lf 139104127590573) (lf 139104127590573)) (lf 79169333739536)))) (node (node (node (node (lf 1597587) (lf 954870333587488792) (lf 1597587) (lf 1597587)) (node (lf 130303739125901) (lf 9298113859841822457880) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772246155) (lf 2056280) (lf 15772246155) (lf 15772246155)) (node (lf 1080995317913796782) (lf 8560118002699601379364) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5167489035) (lf 864791194952532022) (lf 5167489035) (lf 5167489035)) (node (lf 134702591025301) (lf 1008922871206674462) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133264076821) (lf 91268592222216) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986815033) (lf 130855037943876) (lf 7986815033) (lf 7986815033))) (node (node (lf 99516071190661) (lf 7084234350616960499728) (lf 99516071190661) (lf 99516071190661)) (node (lf 516147) (lf 7822320306140008218676) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 134149814779916) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 1153049060304551992) (lf 3408159) (lf 3408159))) (node (node (lf 794689) (lf 9298167898639304491024) (lf 794689) (lf 794689)) (node (lf 1614019) (lf 8855446073854818779212) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 6789149498030877360148) (lf 16577847527) (lf 16577847527)) (lf 3440987))) (node (node (node (lf 13221601413) (lf 105557613084702) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 819750793317302302) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062962225558880396) (lf 891820488761327684) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419363565) (lf 9003074047650059616292) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1171471) (lf 1008911876090232867) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 7379562415175108132908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 828737103596027912) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436585663037500) (lf 15838576728) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10268893319) (lf 954842291477135376) (lf 10268893319) (lf 10268893319)) (node (lf 2056363) (lf 8265006136212335362102) (lf 2056363) (lf 2056363)) (node (lf 12986944728738600517712) (lf 1062926485121859596) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473717) (lf 1044942872669519940) (lf 3473717) (lf 3473717))) (node (node (lf 1368103) (lf 7379472332187444281368) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 882790748243132424) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108541542600) (lf 9076626827968315326484) (lf 128108541542600) (lf 128108541542600)) (lf 3285391))) (node (node (node (lf 11208302727) (lf 138546786885662) (lf 11208302727) (lf 11208302727)) (node (lf 3691421747) (lf 1080962874132037662) (lf 3691421747) (lf 3691421747)) (node (lf 44535523155985) (lf 127553751547992) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 828753596807315494) (lf 2007157) (lf 2007157))) (node (node (lf 1140973577) (lf 954875276826345539) (lf 1140973577) (lf 1140973577)) (node (lf 135801968320663) (lf 8855446056262632734764) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210304249880) (lf 140746615816200) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 141304224686305) (lf 17181818990) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 3825410057) (lf 9297942718657935556624) (lf 3825410057) (lf 3825410057)) (node (lf 16980123837) (lf 7822320312737077985344) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 101164599672846) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 1153052359779008582) (lf 3547567) (lf 3547567))) (node (node (lf 7046750245) (lf 810731501045317656) (lf 7046750245) (lf 7046750245)) (node (lf 48933166964805) (lf 85221681266702) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792233005) (lf 1153055654958497812) (lf 68726792233005) (lf 68726792233005)) (lf 3473789))) (node (node (node (lf 110511187370117) (lf 1008901984982138926) (lf 110511187370117) (lf 110511187370117)) (node (lf 64324987412517) (lf 1135012667535654942) (lf 64324987412517) (lf 64324987412517)) (node (lf 101553901350691461298454544) (lf 5534689829625983565832) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1135041812513980596) (lf 9076897053841562697766) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5570224147) (lf 1135023665269669972) (lf 5570224147) (lf 5570224147)) (node (lf 4362543157) (lf 954858784151945262) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 738667310608580620) (lf 1728667) (lf 1728667)) (node (lf 3178761) (lf 1153030368606601272) (lf 3178761) (lf 3178761))) (node (node (lf 1279072875734794252) (lf 8265006115321614434320) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 12953575599) (lf 8265060189303468556360) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 1098956382189256718) (lf 15638241445) (lf 15638241445)) (node (lf 3457359) (lf 1099009158747635800) (lf 3457359) (lf 3457359))) (node (node (lf 11745468587) (lf 900803493592891416) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 90170356072484) (lf 48933703852041) (lf 48933703852041)) (node (lf 8855504637150434525356) (lf 6789149506826970382372) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 819744752043212816))))) (node (node (node (node (node (lf 1138821) (lf 1134996725959720976) (lf 1138821) (lf 1138821)) (node (lf 15771984011) (lf 918817892102406168) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147913) (lf 91269867700262) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211051) (lf 107763145932836) (lf 7584211051) (lf 7584211051))) (node (node (lf 900803498022609030) (lf 819754099167117364) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 93091568025198314593337380) (lf 1080973869248479262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 8707529810309797806088) (lf 16309199059) (lf 16309199059)) (node (lf 2023543) (lf 12348751928) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 1080987068958376032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532537) (lf 9298167915131978907694) (lf 532537) (lf 532537)) (node (lf 6510321749) (lf 8560036924712169029644) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 1098979471933440056) (lf 3244303) (lf 3244303))) (node (node (lf 532511) (lf 9298059812248247402512) (lf 532511) (lf 532511)) (node (lf 141300197728441) (lf 8265096218100487585864) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 6789077440436839301140) (lf 16443547813) (lf 16443547813)) (node (lf 3293523) (lf 9076897090125446414440) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4630585349) (lf 1134996726496591896) (lf 4630585349) (lf 4630585349)) (node (lf 846771849111306380) (lf 810742494416699422) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162573) (lf 15973179502) (lf 59928820162573) (lf 59928820162573)) (node (lf 1974385) (lf 9002893903664964468772) (lf 1974385) (lf 1974385))) (node (node (lf 95117487743115) (lf 1008906378532118582) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857885867424759956) (lf 1135039055815114782) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 9002758780282980319240) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7047159865) (lf 129755660517446) (lf 7047159865) (lf 7047159865))) (node (node (lf 954846693886673028) (lf 8264825971336519286800) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1548467) (lf 8855355988668131672116) (lf 1548467) (lf 1548467)) (node (lf 1135030266232471756) (lf 8707691942095406694412) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3375405) (lf 1153055657374416952) (lf 3375405) (lf 3375405))) (node (node (lf 1466531) (lf 819738698689265688) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 1080987063388209230) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 9932832788) (lf 15503777959) (lf 15503777959)) (lf 3375457))) (node (node (node (lf 1105927) (lf 112155286855710) (lf 1105927) (lf 1105927)) (node (lf 131403384971407) (lf 954858784151683102) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028331806791) (lf 138001997496390) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507124990184) (lf 107763280150566) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 81604190059559036492267526) (lf 1080969471201927232) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135802102669491) (lf 7822320301741961707564) (lf 135802102669491) (lf 135802102669491)) (node (lf 135254830104726) (lf 882780299124572168) (lf 135254830104726) (lf 135254830104726)) (node (lf 141304224719037) (lf 129757942218856) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1253401) (lf 7084324422609508073488) (lf 1253401) (lf 1253401)) (node (lf 4362575917) (lf 9298059833138968330294) (lf 4362575917) (lf 4362575917)) (node (lf 17181712606) (lf 9076842996352382992396) (lf 17181712606) (lf 17181712606)) (node (lf 3424567) (lf 9076843027138708570180) (lf 3424567) (lf 3424567))) (node (node (lf 100617059360903) (lf 8855211858086892765208) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172895966150788) (lf 1044920334828765192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943819) (lf 8560181044298291658772) (lf 16040943819) (lf 16040943819)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 819749701120606252) (lf 11208417415) (lf 11208417415)) (node (lf 12282405043) (lf 100060793061406) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434513) (lf 1130533264412213352) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852564533) (lf 8560172046994641551398) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957261) (lf 116553870327875) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 7379562416274619760686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 9003056017858387312648) (lf 1827037) (lf 1827037)) (node (lf 141304157569216) (lf 882806687940509752) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 101715094462601) (lf 8264952072126085890064) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592311) (lf 8265060184905422045248) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 17181032462) (lf 1990851) (lf 1990851)) (node (lf 3162439) (lf 1062977062656868432) (lf 3162439) (lf 3162439))) (node (node (lf 7046897701) (lf 7084369463003828371480) (lf 7046897701) (lf 7046897701)) (node (lf 44535120453641) (lf 16845537300) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104396091621) (lf 129752439291926) (lf 139104396091621) (lf 139104396091621)) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 774708756306296856) (lf 1138823) (lf 1138823)) (node (lf 11068316684945203691532) (lf 9298077831044803428376) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044945627757707400) (lf 13154607172) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960495) (lf 127554355527716) (lf 7449960495) (lf 7449960495))) (node (node (lf 11476770955) (lf 98966985883700) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740181) (lf 1008918473160097822) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 8781325793804024987656) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 134152767569976) (lf 16577880247) (lf 16577880247))) (node (node (lf 3556974613) (lf 1135030264486920288) (lf 3556974613) (lf 3556974613)) (node (lf 106115288719513) (lf 7379562419573154644020) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241820749) (lf 107761535320076) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 1098979471933505592) (lf 3375389) (lf 3375389))) (node (node (lf 4362330129) (lf 9298077826646756917264) (lf 4362330129) (lf 4362330129)) (node (lf 140750441922748) (lf 9298167929425630068808) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927751) (lf 90169885884436) (lf 7449927751) (lf 7449927751)) (lf 3490133))) (node (node (node (lf 4630814725) (lf 95662008287262) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763625100) (lf 918828887084204062) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114947084) (lf 16510050422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722695761) (lf 9002902910864219226148) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112711552868493) (lf 900825489529700416) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 7527082324569524437036) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 9127460872) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693418338057388088) (lf 15570108496) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1237015) (lf 783705503086919696) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 8265096207105371308084) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 882782498684698636) (lf 6510338079) (lf 6510338079)) (node (lf 3359023) (lf 9002902928456405270596) (lf 3359023) (lf 3359023))) (node (node (lf 99517413499013) (lf 83568118448152) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 9298240000213807661152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584161865) (lf 134150351650836) (lf 7584161865) (lf 7584161865)) (lf 3490145))) (node (node (node (lf 1543626759) (lf 116553870237726) (lf 1543626759) (lf 1543626759)) (node (lf 855780147877691534) (lf 819754091852234782) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929465414) (lf 1130531063107223622) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577896691) (lf 127554489745446) (lf 16577896691) (lf 16577896691))) (node (node (lf 79174434898054) (lf 1008916274136809507) (lf 79174434898054) (lf 79174434898054)) (node (lf 101717107859607) (lf 7822338316140471222316) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 1153029265873731592) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513899808129212) (lf 17181769832) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1677910025) (lf 8855211853688846254096) (lf 1677910025) (lf 1677910025)) (node (lf 499765) (lf 1008906378532208694) (lf 499765) (lf 499765)) (node (lf 1892581) (lf 1153055654421626892) (lf 1892581) (lf 1892581)) (node (lf 3473723) (lf 108857557385286) (lf 3473723) (lf 3473723))) (node (node (lf 819750800901554310) (lf 783709903281045528) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217785703672605851654) (lf 16845471756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68726792478765) (lf 1044916484390453268) (lf 68726792478765) (lf 68726792478765)) (lf 3539321))) (node (node (node (lf 1122313) (lf 918841537910636588) (lf 1122313) (lf 1122313)) (node (lf 16308953267) (lf 1135007169977434142) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192781) (lf 1130538762775740532) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104664576181) (lf 1071947978161913894) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 79724123619464) (lf 131952334995534) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825655861) (lf 9298023799943902789678) (lf 3825655861) (lf 3825655861)) (node (lf 1810587) (lf 6124985642184786214924) (lf 1810587) (lf 1810587)) (node (lf 1157563658807279808) (lf 9002893914660080746552) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 101165338640532) (lf 819734302253563920) (lf 101165338640532) (lf 101165338640532)) (node (lf 4228309039) (lf 1135012667535769664) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 8781478919489890746382) (lf 7852630117) (lf 7852630117)) (node (lf 3342663) (lf 140753461166160) (lf 3342663) (lf 3342663))) (node (node (lf 10920940896786177097736) (lf 7379562404179991855128) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 48933703852101) (lf 10403102742) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104396091565) (lf 828744800714293270) (lf 139104396091565) (lf 139104396091565)) (lf 3539327)))) (node (node (node (node (lf 1204363) (lf 864780748853870616) (lf 1204363) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 1134990677303214104) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 1269840) (lf 5302231115) (lf 5302231115)) (node (lf 132507192090799) (lf 135250937036836) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13624500363) (lf 1008913530995081268) (lf 13624500363) (lf 13624500363)) (node (lf 134702859493557) (lf 123151745400862) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135158341) (lf 8560027915313891016712) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913369) (lf 13153992772) (lf 7986913369) (lf 7986913369))) (node (node (lf 99516071190675) (lf 6346364587667236257808) (lf 99516071190675) (lf 99516071190675)) (node (lf 105565532897432) (lf 9298023803242437673012) (lf 105565532897432) (lf 105565532897432)) (node (lf 761933) (lf 127552744914956) (lf 761933) (lf 761933)) (node (lf 3490077) (lf 8781695115361749106744) (lf 3490077) (lf 3490077))) (node (node (lf 794649) (lf 8855391997673941401616) (lf 794649) (lf 794649)) (node (lf 581699) (lf 1135019264605536332) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 8707601874500905631764) (lf 16577798375) (lf 16577798375)) (lf 3342681))) (node (node (node (lf 13221568645) (lf 100060054863902) (lf 13221568645) (lf 13221568645)) (node (lf 11142112669538808283150) (lf 1080958476085461022) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886822541) (lf 138001057972280) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662138960) (lf 8707908128071660404772) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 918828891648401546) (lf 105558351306816) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424633159703) (lf 8855247897879028072492) (lf 65424633159703) (lf 65424633159703)) (node (lf 990909030104334484) (lf 130851011411976) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056427) (lf 16509747280) (lf 2056427) (lf 2056427))) (node (node (lf 100615582834835) (lf 900799095143383056) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466539) (lf 9298239976024551850036) (lf 1466539) (lf 1466539)) (node (lf 1843423) (lf 1044912086343876620) (lf 1843423) (lf 1843423)) (node (lf 3375413) (lf 1071964470836330564) (lf 3375413) (lf 3375413))) (node (node (lf 1026915284114751620) (lf 1134990677302820888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907571875973) (lf 747682759421771784) (lf 125907571875973) (lf 125907571875973)) (node (lf 1080992019110461640) (lf 8560117993903508357140) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3260771))) (node (node (node (lf 4765048839) (lf 131948911812638) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664227982) (lf 98961281417246) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523156041) (lf 138004279394384) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880243) (lf 135251071254566) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 1135017065582231619) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 1135001672419491884) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288969) (lf 74772696924168) (lf 6510288969) (lf 6510288969)) (node (lf 210014640521278) (lf 17181802604) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 3825410069) (lf 783705505234534416) (lf 3825410069) (lf 3825410069)) (node (lf 1024061) (lf 9298167919530025418806) (lf 1024061) (lf 1024061)) (node (lf 1876131) (lf 91268994875406) (lf 1876131) (lf 1876131)) (node (lf 3408193) (lf 140750776565830) (lf 3408193) (lf 3408193))) (node (node (lf 8486322024707295297670) (lf 7084360455804573614104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035937878814244998) (lf 16845488142) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129722466349) (lf 9003056024455457079316) (lf 62129722466349) (lf 62129722466349)) (lf 3391869))) (node (node (node (lf 110511187370119) (lf 810743601377476654) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339638579237) (lf 954868679756480542) (lf 31339638579237) (lf 31339638579237)) (node (lf 101553901350691461298487368) (lf 9002641686692668473352) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 139104664330421) (lf 8781695105466144456742) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9731932296) (lf 1008922871206674499) (lf 9731932296) (lf 9731932296)) (node (lf 4362543159) (lf 9298059828740921819182) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 82472767504396) (lf 1826971) (lf 1826971)) (node (lf 3482023) (lf 891813887195267128) (lf 3482023) (lf 3482023))) (node (node (lf 1269907) (lf 7527136352371890192400) (lf 1269907) (lf 1269907)) (node (lf 516143) (lf 9298167925027583557696) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 8560172033800502018062) (lf 15906709733) (lf 15906709733)) (node (lf 3490125) (lf 140753058463832) (lf 3490125) (lf 3490125))) (node (node (lf 3154485291) (lf 8265006119719660945432) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 747687708499165220) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127393965) (lf 1071939182068957206) (lf 139104127393965) (lf 139104127393965)) (lf 107212047630352)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008895936929988632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 8855446045267516456984) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053954476615417994) (lf 15570526312) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080995317913796782) (lf 8707691955289546227748) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3020038157) (lf 900819991971561526) (lf 3020038157) (lf 3020038157)) (node (lf 134702859460757) (lf 1080980466318344222) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610181) (lf 6789149491433807593480) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986683961) (lf 134153572876356) (lf 7986683961) (lf 7986683961))) (node (node (lf 117108257235077) (lf 7379382255796850196496) (lf 117108257235077) (lf 117108257235077)) (node (lf 516139) (lf 8265042163909842763828) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 7231952416195958210572) (lf 16980386013) (lf 16980386013)) (node (lf 3490079) (lf 8781713129760258621496) (lf 3490079) (lf 3490079))) (node (node (lf 417827) (lf 9298239956233342550032) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 9298167931624653324364) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 747678907909849108) (lf 16040911047) (lf 16040911047)) (lf 3473755))) (node (node (node (lf 11074183301) (lf 107215269134366) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594819598) (lf 864786790262095902) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1062970472097464460) (lf 107762542116932) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303419363561) (lf 9076897052742051069988) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 25840603766799) (lf 1008911880586788928) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104703966975552176150) (lf 7527136367765052981292) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14966907031) (lf 828737104132898824) (lf 14966907031) (lf 14966907031)) (node (lf 1711436585662906428) (lf 15972810840) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 12282175639) (lf 1008885487810887696) (lf 12282175639) (lf 12282175639)) (node (lf 2056347) (lf 9298023804341949300790) (lf 2056347) (lf 2056347)) (node (lf 140752589668572) (lf 1098955282677694476) (lf 140752589668572) (lf 140752589668572)) (node (lf 3506485) (lf 1062957271447437380) (lf 3506485) (lf 3506485))) (node (node (lf 3691372583) (lf 7527046284777389129752) (lf 3691372583) (lf 3691372583)) (node (lf 8412670172896167502018) (lf 891797947497889800) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131957033582792) (lf 7305793440084505690132) (lf 131957033582792) (lf 131957033582792)) (lf 3375473))) (node (node (node (lf 13355786375) (lf 138549404860446) (lf 13355786375) (lf 13355786375)) (node (lf 7717953587) (lf 1135006070465789982) (lf 7717953587) (lf 7717953587)) (node (lf 53331750412361) (lf 138004279394392) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389566579) (lf 8560118003799113007142) (lf 8389566579) (lf 8389566579))) (node (node (lf 44531361898505) (lf 954875284275494988) (lf 44531361898505) (lf 44531361898505)) (node (lf 7010591510958326464662) (lf 9298167914032467279916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 1044909887320686600) (lf 778333) (lf 778333)) (node (lf 141304224686273) (lf 17181868148) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 5972893705) (lf 7084360451406527102992) (lf 5972893705) (lf 5972893705)) (node (lf 12685058221) (lf 8265042170506912530496) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 9530114062) (lf 1892515) (lf 1892515)) (node (lf 3178821) (lf 127550328864848) (lf 3178821) (lf 3178821))) (node (node (lf 3825524745) (lf 7822230218754297856024) (lf 3825524745) (lf 3825524745)) (node (lf 57729259987013) (lf 1071941932995690510) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104396091627) (lf 90170020102166) (lf 139104396091627) (lf 139104396091627)) (lf 3506557))) (node (node (node (lf 110511187435657) (lf 1008901980485607470) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339638464533) (lf 918844280247222302) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901350691461164236816) (lf 81372987424776) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1135041812513849524) (lf 1153056755678101542) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10134659219) (lf 1135023662652096579) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 1008901980485697582) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 8560027917512914272268) (lf 2056395) (lf 2056395)) (node (lf 3211529) (lf 101160975990840) (lf 3211529) (lf 3211529))) (node (node (lf 2080563215) (lf 8855301925681393827856) (lf 2080563215) (lf 2080563215)) (node (lf 12819292335) (lf 8855355999663247949896) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 1044913185855569934) (lf 16443613413) (lf 16443613413)) (node (lf 3539279) (lf 1108019656671527000) (lf 3539279) (lf 3539279))) (node (node (lf 11611234443) (lf 7822320290746845429784) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 1044925283906158628) (lf 57729796874249) (lf 57729796874249)) (node (lf 9298240007368015970476) (lf 8560036937906308562980) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 864780748316999696))))) (node (node (node (node (node (lf 1204357) (lf 89620398456856) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 7822338305145354944536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 1044926383417786406) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211023) (lf 108862657576996) (lf 7584211023) (lf 7584211023))) (node (node (lf 900803498022609028) (lf 864790095440904244) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 93091568025198314593337364) (lf 1135017065582231582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 6789077433839769534472) (lf 14295916691) (lf 14295916691)) (node (lf 974963) (lf 127555697705016) (lf 974963) (lf 974963))) (node (node (lf 1220629) (lf 1135030259721961507) (lf 1220629) (lf 1220629)) (node (lf 466969) (lf 7084369478396991160372) (lf 466969) (lf 466969)) (node (lf 6510321741) (lf 9002758782482003574796) (lf 6510321741) (lf 6510321741)) (node (lf 3162391) (lf 1107986671322398776) (lf 3162391) (lf 3162391))) (node (node (lf 794655) (lf 7822338300747308433424) (lf 794655) (lf 794655)) (node (lf 106115624304824) (lf 8855392028460266979400) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 675621313871790100) (lf 15369543845) (lf 15369543845)) (node (lf 3375445) (lf 1153055660595642472) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483134469) (lf 94568939094046) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674276) (lf 819749693805658142) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 16846274670) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 1153029267752779812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112709673787531) (lf 1008913531129298998) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002839869819446395028) (lf 7379481350381815316524) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974708232082422267924) (lf 101164197019656) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1693418338862825560) (lf 135253218738246) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 954862087250813074) (lf 8855121781696298680336) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1548459) (lf 9298077846437966217268) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 8781478918390379118604) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 891820483728162884) (lf 3391789) (lf 3391789))) (node (node (lf 1351717) (lf 864774695634059288) (lf 1351717) (lf 1351717)) (node (lf 46734412128261) (lf 1135030259721961550) (lf 46734412128261) (lf 46734412128261)) (node (lf 1908841) (lf 127553281785876) (lf 1908841) (lf 1908841)) (lf 3408225))) (node (node (node (lf 1543577607) (lf 10939383838) (lf 1543577607) (lf 1543577607)) (node (lf 131404458746023) (lf 1008901980485435422) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523106831) (lf 108862053744710) (lf 44535523106831) (lf 44535523106831)) (node (lf 140753663541484) (lf 108862791794726) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 96216999387275) (lf 1135012670153392192) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015777091751) (lf 8265042159511796252716) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254024700054) (lf 882780299661443080) (lf 135254024700054) (lf 135254024700054)) (node (lf 9445872513900345131228) (lf 130857453863016) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1677910037) (lf 7379472327789397770256) (lf 1677910037) (lf 1677910037)) (node (lf 532541) (lf 918834384776822838) (lf 532541) (lf 532541)) (node (lf 17181712604) (lf 1153049057351761932) (lf 17181712604) (lf 17181712604)) (node (lf 3359035) (lf 1153049061109858372) (lf 3359035) (lf 3359035))) (node (node (lf 127005875364007) (lf 9297933715856727310360) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 1130531058946473992) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 9002902902068126203924) (lf 15772246187) (lf 15772246187)) (lf 3375481))) (node (node (node (lf 13355901063) (lf 864785697394393132) (lf 13355901063) (lf 13355901063)) (node (lf 12148170899) (lf 954863182198259742) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 1130534363923857512) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852433461) (lf 891803991590617126) (lf 7852433461) (lf 7852433461))) (node (node (lf 5435957257) (lf 123156241842254) (lf 5435957257) (lf 5435957257)) (node (lf 9076653868811560468630) (lf 7527136368864564609070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 78074720927756) (lf 1810643) (lf 1810643)) (node (lf 141304157438144) (lf 8560172056890246201400) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 101715094446217) (lf 9297969740255699828752) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592303) (lf 8855355995265201438784) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 7231952417295469838350) (lf 1990819) (lf 1990819)) (node (lf 3211591) (lf 1099005860212703312) (lf 3211591) (lf 3211591))) (node (node (lf 7046733833) (lf 819738700300075032) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745223) (lf 1130531059751780372) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507057823949) (lf 135249997512726) (lf 132507057823949) (lf 132507057823949)) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 783715955561054232) (lf 1204359) (lf 1204359)) (node (lf 11068532865973856059428) (lf 954846689524039704) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044945627757707400) (lf 16845930564) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449927759) (lf 129753378816036) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624254603) (lf 954862087988478004) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573477) (lf 1080976068271767582) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972369477) (lf 6125057697579801018376) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781943) (lf 135252279214136) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704458261) (lf 1135039058432458864) (lf 5704458261) (lf 5704458261)) (node (lf 106115288703129) (lf 7822284277342989189172) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369941) (lf 108861046964236) (lf 8389369941) (lf 8389369941)) (node (lf 3391773) (lf 1107986671322464312) (lf 3391773) (lf 3391773))) (node (node (lf 6510092319) (lf 1080943082922950672) (lf 6510092319) (lf 6510092319)) (node (lf 140750441922744) (lf 9298239987019668127816) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986798663) (lf 6789140490831622602772) (lf 7986798663) (lf 7986798663)) (lf 3178841))) (node (node (node (lf 9463472261) (lf 98966985670686) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 94563234840606) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 16846340214) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312605488510992464) (lf 1044925280483475492) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 112711552835717) (lf 918839888039215168) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772698647) (lf 810742496161595436) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 9127526408) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693417238545760312) (lf 15838576720) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 30238650343447) (lf 810727101253795856) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564843) (lf 8855392017465150701620) (lf 1564843) (lf 1564843)) (node (lf 778319) (lf 8560172032700990390284) (lf 778319) (lf 778319)) (node (lf 3457327) (lf 1153030369411907652) (lf 3457327) (lf 3457327))) (node (node (lf 125906229502117) (lf 954846689523646488) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 698139315229851656) (lf 117111747322053) (lf 117111747322053)) (node (lf 860233) (lf 17181081620) (lf 860233) (lf 860233)) (lf 3514795))) (node (node (node (lf 4764852231) (lf 123156241842206) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664260774) (lf 864790088797028382) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100948774286038799349235726) (lf 1071965573368102982) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662547) (lf 129753513033766) (lf 16443662547) (lf 16443662547))) (node (node (lf 95667176464522) (lf 1008916274136809539) (lf 95667176464522) (lf 95667176464522)) (node (lf 135802102669479) (lf 8265060173910305767468) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 891787498379329544) (lf 5973385289) (lf 5973385289)) (node (lf 9335178535360133824700) (lf 130857722298476) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5972893719) (lf 9297933711458680799248) (lf 5972893719) (lf 5972893719)) (node (lf 8389107765) (lf 1135007169977630774) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 1153056753933271052) (lf 1925349) (lf 1925349)) (node (lf 3522875) (lf 1044943972181082182) (lf 3522875) (lf 3522875))) (node (node (lf 1035927981531652258) (lf 8264925054926368129048) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736542807803314182) (lf 1130531059214909452) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 59930564993069) (lf 1062930883168370708) (lf 59930564993069) (lf 59930564993069)) (lf 3187075))) (node (node (node (lf 79791760533807327459983364) (lf 1008900885470511148) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16308920467) (lf 900825483422728222) (lf 16308920467) (lf 16308920467)) (node (lf 62127843418129) (lf 76974940848136) (lf 62127843418129) (lf 62127843418129)) (node (lf 134706483601589) (lf 1098969576328790054) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 79724123619464) (lf 131948912164931) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772813337) (lf 900815588220796974) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827027) (lf 666609716570521612) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 9076680890955053170744) (lf 3260675) (lf 3260675))) (node (node (lf 828746454143238280) (lf 8264961079325340647440) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309023) (lf 8265096213702441074752) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 9002839848374808018958) (lf 7315693637) (lf 7315693637)) (node (lf 3375437) (lf 1062977062656868440) (lf 3375437) (lf 3375437))) (node (node (lf 1333122668064718856) (lf 7527136356769936703512) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 57729796874309) (lf 882790749182656534) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057627309) (lf 9002839852772854530070) (lf 132507057627309) (lf 132507057627309)) (lf 79167186255888)))) (node (node (node (node (lf 1335435) (lf 878307490654584856) (lf 1335435) (lf 1335435)) (node (lf 11068532865973856010252) (lf 8265096191712208519192) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15772262603) (lf 2056272) (lf 15772262603) (lf 15772262603)) (node (lf 132507192058031) (lf 17181212708) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7453250302387237781643) (lf 1080962877555081268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 131948912164894) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 8707601867903835865096) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913337) (lf 13154058308) (lf 7986913337) (lf 7986913337))) (node (node (lf 117108257235091) (lf 6420151563962208682000) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565532881048) (lf 7527172400960118521908) (lf 105565532881048) (lf 105565532881048)) (node (lf 1024093) (lf 129751768203276) (lf 1024093) (lf 1024093)) (node (lf 3522845) (lf 9003056044246666379320) (lf 3522845) (lf 3522845))) (node (node (lf 532497) (lf 9298113855443775946768) (lf 532497) (lf 532497)) (node (lf 614467) (lf 8265096220299510841420) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 9002749779680795328532) (lf 15638257863) (lf 15638257863)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 105557411520542) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594852390) (lf 1135001672419213342) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062970472097464516) (lf 138001058037816) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792527921232) (lf 9003056033251550101540) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 918828891447050372) (lf 954868685058244672) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93694038668630720082395158) (lf 9297969755648862617644) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364884) (lf 134149546344456) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2072701) (lf 2097232) (lf 2072701) (lf 2072701))) (node (node (lf 10268893331) (lf 918813493921300496) (lf 10268893331) (lf 10268893331)) (node (lf 1466523) (lf 7379562420672666271798) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 1098955282677628940) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 1098986069003206724) (lf 3391797) (lf 3391797))) (node (node (lf 1026919682161262724) (lf 6641602569237720039448) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377247941) (lf 10402988040) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957033582820) (lf 8707691946493453205524) (lf 131957033582820) (lf 131957033582820)) (lf 3309923))) (node (node (node (lf 9597689991) (lf 131952334995486) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 954862082686615582) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 138005084799056) (lf 53331750412365) (lf 53331750412365)) (node (lf 16309182643) (lf 17181229094) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973581) (lf 112155421147203) (lf 1140973581) (lf 1140973581)) (node (lf 135801968418967) (lf 8265096202707324796972) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288921) (lf 1044909887320621064) (lf 6510288921) (lf 6510288921)) (node (lf 210014103650366) (lf 134156391448686) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 5972893717) (lf 8264925050528321617936) (lf 5972893717) (lf 5972893717)) (node (lf 12953559221) (lf 7527172407557188288576) (lf 12953559221) (lf 12953559221)) (node (lf 1925351) (lf 747675608838094862) (lf 1925351) (lf 1925351)) (node (lf 3473729) (lf 1044943972181147718) (lf 3473729) (lf 3473729))) (node (node (lf 3825524773) (lf 7379508360984463310872) (lf 3825524773) (lf 3825524773)) (node (lf 1646665) (lf 891797947900542990) (lf 1646665) (lf 1646665)) (node (lf 68726792429613) (lf 9003074038853966594068) (lf 68726792429613) (lf 68726792429613)) (lf 3416479))) (node (node (node (lf 84122371432581) (lf 819750800632234030) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339638579221) (lf 1008911876090232862) (lf 31339638579221) (lf 31339638579221)) (node (lf 101553310987325458780586000) (lf 9076428662987640897544) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 134705544077493) (lf 9003056034351061729318) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1204243) (lf 1008922877850550356) (lf 1204243) (lf 1204243)) (node (lf 466999) (lf 8265060175009817395246) (lf 466999) (lf 466999)) (node (lf 1728715) (lf 675616915825278988) (lf 1728715) (lf 1728715)) (node (lf 3514795) (lf 8560181064089500958776) (lf 3514795) (lf 3514795))) (node (node (lf 1269899) (lf 864770298527350800) (lf 1269899) (lf 1269899)) (node (lf 516127) (lf 918844280381472840) (lf 516127) (lf 516127)) (node (lf 16443580645) (lf 891790797451083790) (lf 16443580645) (lf 16443580645)) (node (lf 3359055) (lf 1099008059235991640) (lf 3359055) (lf 3359055))) (node (node (lf 3020251147) (lf 9298023787849274884120) (lf 3020251147) (lf 3020251147)) (node (lf 57729259970569) (lf 11007123492) (lf 57729259970569) (lf 57729259970569)) (node (lf 9298240007368016167116) (lf 1098960780235833366) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 774708755769425936)))) (node (node (node (node (lf 1089541) (lf 1008889885857701912) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 9298167903037351002136) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 16846225512) (lf 1679437) (lf 1679437)) (node (lf 131957436268718) (lf 9002839860469435924516) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 5167521805) (lf 954863187500105782) (lf 5167521805) (lf 5167521805)) (node (lf 134702322458773) (lf 1135023662652096542) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 747672310303211528) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852597337) (lf 17181474884) (lf 7852597337) (lf 7852597337))) (node (node (lf 117110136316053) (lf 7526956208386795044880) (lf 117110136316053) (lf 117110136316053)) (node (lf 417835) (lf 8855337974269622157364) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 828739302619283468) (lf 14832804045) (lf 14832804045)) (node (lf 3375401) (lf 9003074058645175894072) (lf 3375401) (lf 3375401))) (node (node (lf 1351843) (lf 774702701744472088) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 9298239989218691383372) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 8560036929110215540756) (lf 16040911015) (lf 16040911015)) (lf 3490139))) (node (node (node (lf 13221666949) (lf 109962102112286) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943849737030778894) (lf 900815587817930782) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854107422429315212) (lf 138001863344196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419347177) (lf 1153055656032239652) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 43432789811215) (lf 1008911876090257472) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730989123407757334) (lf 8265006130714777223212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577519767) (lf 8560117987306438590472) (lf 16577519767) (lf 16577519767)) (node (lf 1711436585126035516) (lf 16375513176) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 12282159251) (lf 1080943082922557456) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150015983770) (lf 900819986267308086) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101313244) (lf 1107962482066653196) (lf 15101313244) (lf 15101313244)) (node (lf 3522869) (lf 1098986069003272260) (lf 3522869) (lf 3522869))) (node (node (lf 6912598055) (lf 774702704026288152) (lf 6912598055) (lf 6912598055)) (node (lf 7822338331541218279556) (lf 1130512367248523272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131957033566408) (lf 882786896731209748) (lf 131957033566408) (lf 131957033566408)) (lf 3408241))) (node (node (node (lf 10134610055) (lf 138546787147806) (lf 10134610055) (lf 10134610055)) (node (lf 3691405331) (lf 864791188308672542) (lf 3691405331) (lf 3691405331)) (node (lf 62127843434569) (lf 138004547862616) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852679221) (lf 8707691956389057855526) (lf 7852679221) (lf 7852679221))) (node (node (lf 5435957263) (lf 1008918473160097859) (lf 5435957263) (lf 5435957263)) (node (lf 9076653869361651925158) (lf 8264952088618760306734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 1071931485487562760) (lf 761939) (lf 761939)) (node (lf 141304224555201) (lf 17181884534) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 5973155865) (lf 7379508356586416799760) (lf 5973155865) (lf 5973155865)) (node (lf 16980091061) (lf 8855337980866691924032) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 127552879132686) (lf 1990891) (lf 1990891)) (node (lf 3195205) (lf 129749620555856) (lf 3195205) (lf 3195205))) (node (node (lf 7046897703) (lf 8264952076524132401176) (lf 7046897703) (lf 7046897703)) (node (lf 40136939708425) (lf 1130534357884059662) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057873101) (lf 8560027923010472411158) (lf 132507057873101) (lf 132507057873101)) (lf 3539325))) (node (node (node (lf 684626317392527492) (lf 1008913530592428078) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 64325255864357) (lf 109956397858846) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 6789068426640514777096) (lf 1728595) (lf 1728595)) (node (lf 1103514964915290292) (lf 107764488110136) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12013707411) (lf 1080987063388209187) (lf 12013707411) (lf 12013707411)) (node (lf 3825639449) (lf 1135002771931119662) (lf 3825639449) (lf 3825639449)) (node (lf 1663131) (lf 1153011673955860492) (lf 1663131) (lf 1663131)) (node (lf 3227913) (lf 1044936275599687736) (lf 3227913) (lf 3227913))) (node (node (lf 10551960982613777367054) (lf 9298023783451228373008) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581121) (lf 1008916274136858696) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 1098956382189322254) (lf 15906676933) (lf 15906676933)) (node (lf 3178833) (lf 140753863868504) (lf 3178833) (lf 3178833))) (node (node (lf 15772000427) (lf 8265042148516679974936) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 11141341222) (lf 57730333745161) (lf 57730333745161)) (node (lf 9298226494919463764140) (lf 8707610890496253411364) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 878307490117713936))))))
set_option maxRecDepth 524288 in
private def p32133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf3a86ec39521b9439680b8766a0e7157c33c4571872615c424e83ac89930e742019072898f131c27784c8a05b01a481650e389061312870c49f0759187e1cd861ea1bf0e541e781310e161daa86ec58f079d0b9602c808285c70b8c19682e4809b01340be81308973120c25c50db8aee16ea86cc67904d21802382c7c50e09435e003800302851c2e3dd870a8557018c1ea42a785560c9415350d58a32434e29a853ea02b01a480a50d1833e00e40d850cf860e0c144ea50cd81fa048a341cd151a2218ac68c467d8a3214fa300c6830aa219f22fec6010a9e17f2865c51d0db6150a864c5130142414c2ed8213218f1f6c395c7c30e554316331866716e1430e3728544a183161c0dc44ad895a140285fc08b016142f6326867aa17719342c1867aa173188c32250b58a3a1b92859c2cb058a0cfa6c0c37d05b935a66c08d689a4742d469090b31a4542de2a68d6f8a9e186a6b4cd691ad61a7c6b74d819b021a943508d7e9b0335f43518d809e073bfc78186271e0142ae3b887d70ef136c60af81571b611c9e8558726a16b42d469e86a11a7142d635286a31a8542ce34f8d289e0b3c147b38f5d0d463bfa782cf051ec21a8477e4f058d4a1a7c78250958c9a3fb2846d08d212a3572858ca110c26273a857c6b10dcd42b67578eb10c4e3ab2855c7d70fc942a60c881831365429e1bd90228d9b182c36650a58c121b32850c39b0a32146c1e24547833242822a2c54709ca15123a7c7ed06421d6c3a750a385761f9c3a2c7cb0e8942860c881831361427e348909d85b6130a84dc2d1098542661bd861a872306641c85097832e06440c189a6a12b035c6885093811602ca848c177016512162428658a11f022c066508d81be0394673504d851a048a760cec12099422e0d181fd0039422648981871249421e1bd83869efb00442b44f238b220f361ca83cc9e1f3c8c350869f1e1d3c8e79186a51ef94216132833ea1071a5c34a8f08a10306842cf8568932f167c02d81d092cf015c0784963932e259c3308962932f198c3338996a0ff1f4437e507da0c21dfa3b2c7650f9e1bea83dc00f002a0332617cc2b0d2630ba83cc1fb049926062238980a0ef0d6481f507589461f643c5c7cb0f1541ce01a83c2a0e325f4837c185127d194e2b486b30ca61402836c99920d7060c55050698b2616da833c36707011f263ec86ab0de71bcc3e4506586921aea831c5090d710eae1c983aa87930e541e450618f9e1d9282fc0e101ce34426c2c153029a056c6c24bb19226061448d4bafa0be2ec40a38baea0bf054c0a68be0a0bb055c24f8a16a0b707ec19f50598cea1b2a82bc0fd024902e620a8507085502d605a800501714156338866b0ad1414e1a985db0d7d1b3628985d11f310e460c8819713e904ae29186cc824f049c003812a871f067c0198585053206da043c39106460e3a042c08700060212828c03f077d413e7c987a4a09b3ae4743869d1d953b068268e850d363b02826c6a50d323a3a825c579077941260d082cd03a5411e17084c504ca120c09450458aee16da821c26d067d3da628f843c9ec7099416f4f079ec63bf477f86991e0d3d8e7b18f5d0d3a3da27b1c6a50d363d8a820c39b033e010400e44318afe10c41e2503f83f608925eecbdf17ba140281ec58700820f0281dc597206d40e607f833e812f05dc04b47938f761e4a81bc39d07a940d62ce85a5049d40b61ce902c8d030a3c2c286510d0140ce28b850b15b940c6296853115a53eb63de86368ef73eb43bd502f8b821862816c5a507a940ae2d181d283ab06840ea50298202050a813c0fd02851dde3bb87e30f49409608b811d0039408e0fd8252a043147c25a501f834216940ea501d86b60e3280dc7e30eed1cfe32686788df31be439f50198d621b3280bc7d10ebd40562d281d28deb1bd43bd50138fae1c9a808c7d50f4d403e291843ea01b0d647e8500b8ebe1f443c850098e721f2c388500782ee0332802c663069e1af2801c5ab03523832800c5c10bf13ffe7f386329ffb1ce43e587d89ff7166c30c47e18fc21f8c39a4ff983f6093a2dfc54d0d2116f62de854d0b7d3fde2ac855f0c313fd62a6854f0c313fce2978fa09fe31bdc3ee4fef8132172c7e84fed8b361a427f5c6071fb23fa631a8fe78fc21f8c3de4fe58b2616f23e0c6f50f813efe1a88fbe9fc726040c18a7e9fc31b547efcf930fa53f763f28fdb8faa3f227ecc52f0c0e1b427ebc359070d3f261a68fc89fab0c3c7c84fd38346069419f4fd183f608aa7e7c6b106c217d43674fcd8b5618d27e5c057010200140664fc98a2e198c35e470f8fae1c3a7e3cfb907013f163aa87378fae1cda7e1c28b1f753e5e7cb86369f83174c1094fbf8a2e174c35f4fbd84ca3eee0fd835d067d3ee63ea87549f6f145c35e4fb5823e05ca310c5770b69187e2c183c281a3187c2ab8620819f033c00680d09f671fb41c087598df21d62398c6f90e613ec6304868b0da53ebe303852f0d161b427d6c7c30fd13eae36b8fa984763e9e3f4872f8f861cba7d2c6091f4714cc36b4fa18c0e1b5a7cfc37b0dc91cb63f1872c9f3b03f400e4f9b890612da7ccc6330d7e3e5e3df87d58fae1f5238cc7e30e313e563f5871d8f5e1c727c9c7e30fc13e461ab83869f1f0d7411347158fc21f8c3a946f78dee1c527c6c417086d) (ReplayFast.packedGroup 6 0x198435e51f98cc23eda8fbca1903022a728fac6ab23e71bcc3f347518ea21faa8f8c74b0fd5128e3c584a2a3df2e043098af2a3db0dec1c651eb86f6094a8f4c73523cf3e4c8f151e58a5e478e1b891e18d161b52277c4ef0965477e29a8540a3bb0d2c28680a30efb044c0bd47318e621df28edc6a923b31bcc3ec51d78066020a8eac181151d474e0c08a34a3a3060455251cf8b420f528e6c7510fb9472e2c281b2a3931bcc35751c7830228828e2c7db0ee610b28e1c22503fe17da8e0c4b7096646fe01f87caa37b157c2fb4f9186f20c247c851bb807a06c28dcc37702fe1b54096868505c146de2bd81b2a36b06cc0d8854d000607428d9c379061a0e2a8d8c921122e030c48951af8af646b601981b4a357101409e80829f3b017c7ce51278cfe19e41329126a3531e1c25451a781fe09c20eac06103a9469604580f4a347018c7de51a1a0c20f3a3c2c6f50f091ee603087b8a1cb40ec03384c49e474394791518d8b0e46328c5c03d2315467e00181b6a33b00dc094519b83a2090c87d504980ca41228ccc03d0b0a0a7c0db519780760efa8cac58700820f128c9c3791fa94646103833ea31f157c2a7867ea31b01041e1461f807e187a8c5c57b23130a5c0db518780ce40ea8c2c57307553f062b98fc0a307105c2e4518184ca0b828bfc273062145f62d281d08ecb16340258021088a038c1e6876500dd45ee0198080a2f316140db517784ca0df4170517589ca13128b9c35d1fa145c6056843aa2df047c7cd516d826e04128b5c05902ca020a8b4c57b0369459e28c84b522cb13bc29f516387c20f3a864c593219145862c381b6a2bf0d641c3915d865e08aa8adc5870369456602c816500fd455e01981b0a233017420280808883017488c443b887613a422051558bde19120eac2490b3e07523dcc2490f71454e3da8e088eff0c341c3438986f20e222a4c02908461522399c72b0e65152623c87810efe405c8308548a2a318ac708514f84ca0a828a6c5a303a1452e1368484a293080c2b446c58d8a1802258c4b10789451e2ab85f6852b0a541c28316a28b3fd483450ef8b2643ba8a1c76108f111de791907d08ed45062ba85b6a27f0a6c259513d8a3212d289dc51b086d44e6041802f01e144de08c8104a26b0c8c1735133806a15e41e051318b2a16ea86fc1871639432631e85b4a13f16543e747bb8f76380a841c4f10a7d1d863c187608c3f12c430f505985ee2982826c2f7060229327e0c423075515261d5854907991f8e2c583cc8faf15d42da47cb8afe0f023e2c6e1010d1f0e3f287d51f7d1eee70681df1bf11ee62cf81d08f6f27d40c289b08f6b037c6a847af8b46427a3d6c05321bd1e8e1a990c88f430d4c7e0479f81fe41323cec69321051d6e35890588173115c05c43a987260ea21e5c395079512be1f984ae8e2f1d6c38b474b8f5e1d2a3c6c7af0f591dd63d7878c8ea31ebc3ba46f18ea21bc2381c7510e0512063d184808ee71f0c3b947238f861c8a39cc7cb0e711c863e587208e931f5c3a446ef8fae1bba3b8c7d70ee11d363f1874c8e831f8c3a042638f76098a3c1c7c50f05152e3dc854a8f371edc2a547998f6a152a271c7a109c51e5e3cd84e28f0b1e74271474d8f2e138a3a5c79f09c51d263cc84e289031e1424043218e960c82399c74d06411bbe3a4832084c71ccc13140018dde0002378c6f1000143761f490dc85570e7415550c1833e4302242c6b309093c8e02a8f2282571ac4095505187364142897c37b1fad10c61cd8430a0970e6c825410582ea041232cc6b30cb1081e0d1820683a306840e841cf8342073a20ec39f083906e60cf81b8836f067c0db41b3833e06ca0dac19f036907360d081cc877f0e6c1df43c587360f122e4c6b50b911b2e35886ca8d931ac436446c78d621b1a138c1a504e106c60cf81b08d9f1ac43674fb786aa3eda1e0c39b07810ef61cd83bca057019481550e780ca439a80fc069203d40f61cd903c9f9f148c7e7512d866a0cbc16f422d84920342114c229064e08b287fc403206d12be01584ae9f7b167481b49978b8217da123c57f21fd090e1be8fbc83a7016c0d089970b3e090c12381d2a2130e14884512b80b643820e9c1d322530b0419f502b83420b6c81550f183420b3c2d181cea1c3068487847898fae1e22257c3930ad64382256c4af09590eb61c983aca24f0d7c19f50e98afa43a2892c1a1224940560d082cf202944961669014a1eb19342c190f4a1e3168c87851238a3e12da1eac39d00ba0f523a3c7e30e8e0c82890c595223f16ec2a88690a23b0d74154511b8c9a1a4288cc39d0b2e10141ea51178342405288ac03100fd444e1ac8224a22315dc31e906887870e6c1e147058e0a1da2887c577221b16542db510b866a093287bc37905ba0c941c347cf880e43da383c7cf0e0d43fe1cd803b21fd44261498316a20f0a6c18b428d85260a3419f51058b6e16f42bc840aa207156c2ae801ca2030b0c19f50ff886a0f0287ec13d02e1437602590dc8fa30b5416c833e8f671f443d9854aa1f706840e950f98b2e100487bc5790b751d7e3af806ea1eb12c414d867ea1e7005405b50f1859e074a30ec6390b261872877c639205d43b604c80f4a1d741cc2fb50e98c9a1b0c33c507f84060cfa3afd07f0ebd15c60128570a1cf166482443cf872a)) (q (ReplayFast.packedGroup 6 0x298434591db837a3b7c8788e569fc3145c1ac8fe1225e0e1c51f9215065a0de43048a610d161b4c3f287d523f23edc7e4917f9502196c9228a509fc30ba4186830f14c229442d5868b0cc6476c8024b5f855a06f417b8e5d24fe3c5259bcf9123c6298231bc5ab0c6d27b629591e2923b1a2c3554495830224748bf8185092a27b24b9cfe123f116d61b09230892b060c4b9921b092a16d45af85450db60ddc2998b6106aa145c35e87d31f261b548f18685166e3e0609e8f7b8a6a1314273853e8f5f146c29f45b5892a16d43d74ae581524a8a3d7cb6106aa145c35e87d31f263e845ac45b58c4a125428e924316ae2d6428a8459082a14cc3038fa10fca1fa43a486f508fe113422883c70176030c57281fb0a6a1304261813d0f5e15442ac864d1fee16d47bd8f210d4a3e023d7cfed0f5e094224ac49516c2196c33192850cc24a245864fa18a620ddc7d044958cb60d8428e923124861b3c5af8b570b962d6428a8459082a0ddc29986070dae1f943b887490852480c23f849509662d6a952c6090dad4a8e052801ca54309941525243815a17d4921529f89e210f294ec5ab1d0d4a6e34292789f8f3f1c35e517f830a45fa94cc7d31f264a5e29991e2a52b143c35591d90d794a4e1c087531f264782948c3811f721afa947c6071ffd4a368e68428a4031054214517f923a45fc946920124354a361ae8361161a198c5b05201923a45fc0c089ed24020dbc5ac8531250a2d6432d82ad06224a2c5b092311f9e1b3c5af8b570b9616ac22c868b0c0e1b547f3862ea5174a1432d866125132d6c943c11f22ca12da942c5190a3a2d6c3308b60a2ff247490082e922fe2c341ae921b250e0dbc5ac8531250a3edc5b052878fa63e4c5ac853123c54a169188b5f0b5649ea8bfc91d24020ab48bf528384b6260a940c1bb0571260e1a78982a4631474918527f8b3e073a93ec53324f71a2c36a91f30d5149e609e84c4a403247490d921d24f2140c28c851d030a2cdc5ad8b6106160d5458686010cd2044c9008ec90d7a1f4c1bb85331f261b5434c8ebea4030d5417485bd0a8a18fc35e87d90fba1ce437b828902f6069c9005279923a434c90d5277890e041293ac1d91c9949ce0e280c9049949c63ac87cca4631b6c918526f8db61512936c7d3200949a629880c302fd4966112924d8b0206da4c1c2870e721f6435e495f830e060c4c1491d86b224744af9259070e0de492d86252499247648e830d12be496c48e830f061a0ba492c895f24d149ae1ac91eca4d31894299837721be096c3458b890daa498c3f381fb06f61d1415c82bb24cb06ec096824f049a468c93252678906130a932cff71fda131a92cc95f0a660ddc48e835924b246cc1c6808706f60ba4187925b21be2e24931c18715e149664af926312be247492c830d061e496c92f925ca4c71b74930c1871715496692e925906b20e1c1bc925b24bf14cc8f187e50faa061c7e48b1ca4b30d641c3837924b6496492ec1871719496e0c38b40a4b30d641c3832d0a66478c3f287d523f2061c5c28fb7023e196c1525241837a0ae24afc95f0a892e2612d868b037a0ae43a287e723c52c5e28e91de92bf14cc1bb891d0dbe1b84920830d061e494c4af86d70daa181c3458b3e92bf1f943ea85330dbe1b8448e9241061a0c3c929838305d20d640c1895f16420d345a282b78b561f9c37987450fca0ddc345825b0dde0adc15d82b90d5207cc57a812d0376199c127824d171214d424191a30985257e1aa85171f921afc4af85cb0ba22c5c0568fd10456495e07880f503fa495603880d2a4a72e3c5a18b1f1fba478a920c6e10dbe14cc1ac9241171e0e1c19683791686478c3f287d51f6e3f2432d8661163e2e1e152811f170d4906897853306ee490491b86d6a4a33f54927c11f065a0a92920c6e10dbe0d64920838706f22d14926c5bd0b560bdc743524b882a1142920c7e50faa49041aa85170d7e172c8af5243a10610f2920c0990fca1f543878359070e0cb49249243015a0d540c18fb71f92145c0bd865b2482257a924c5130ba2491e1aa86bea48b047c15252438faa1c3c7db8fc906aa145c0bd865b162e490608382a4856f14cc1bb8609037a1b5c3f387e90e8a1cbc15b817d047948fe2d586a8a47b018400e52378c12181c57749f98aa246f248ec181245a060491a8a0106b20ddc2998183123a48dc4fc91ed2477034476d49f9a46e1b7c50183550a2e1b5c3f287d51f923edc35f89d70cc2172c2e889fd13f21464056843d01e203d48b984192473015c06952378c0e27ea91ac181245a48ce3708544a46317b480c522f8a32477a916c18713fd48ae3ee878d0a75418e8f186610fca1f54831522985f21a2c8f1866109a647d28ebc05723ad489e2f79225815a08aa911c50f2009488614d860096ff030c5bf521f80ce409a7ffcfff0dad487690e8193030a26a290ec9ed030229ba90dc187030a2d7290cca850ba229f290bc5d31f7e431c107521586ea0ddc51f521386b647b23bdc77b0899484629784150b8d483e30986d6a41b044c6ed520b84b60d3c3319005021a3ff414352098fca481e3ea90048b8f1b5c3bd8450812b02542e3841ca40b0aa419a8226a4070e8c90185cb0851480e1d1903d0856480604c8228a3ff02640bd51fd8d16198429783710daa3f7c7db51fb8a1e) (ReplayFast.packedGroup 6 0x72442081811376272c5018fbf0fa63e4c7d089fa93970ddc1ad86df23da27ec91b89cb1fe607d40618fa8940312547f0818114013f8691a84949f2b1aac8f986d496bf3e540bf4af386f62bca59bc34b04b60bb40d48283250a085a543c581036521060c0922c86431d14190483f837a08d224ac49514de20fc542884105d22a1c90b89a8950f2104174883f150a12545379215108220fc5428fe1150e1254537850905d214ac1808a5106ae2cdc3f287d516bd298613c817a90834b143ec87390fa63e4c0e4849514de3f84543883f150a210494e8a830a5628ac4d492c323c629841bc8353070e3f541928a510352198c142831b25931b54963c685027a0b82962c83f150a125453781c914563f84543884113524a7454192c30a124014528835716bd4b0e2848353061e0c345288a6104b606a4331900525633ff4142529d935228ac1a986e10f8a0c3c1868a5114c2096c0d48663050a1cd439c8f930fb24a9c53e851b0a86149c8f14841907e2a1424a8a6f1082485e0ca92158f8a2a0a8edd2a71fe205ea420c1c914563f84543849514de21045308309242a294439c86630fb23eda420c49514de20fc5428841039228ac7f08a8706a61a2c90b8a5106ae476c37092b0a3b747b48ed8a3ea42f0434331825b253948561a98309242a294408686630511210626b84d315062a04370922e907f07245158fe1150e0d4c24a8a6f0ba6210417492c314a20c2490b8a6115061a2c96286f3107e48fa962c7e70fb2478c26e86bea5870ba435dc5d306a6198c35d87d90fb61ce439592c18352083c957c31f0509485e24a8a6f10820c3c9575215861206a452848419fc22a1c0e48a2b092a29bc420838706f60de453087c30d164852420c49514de3f8454381c914560d4c1ab8a511f7e1f4c7c981a91082485a90aca3f242a182436952bf84b60bc414252898c4a16ac1809288a57b07d43e987db0e5a1cac95bc7c1046e083c0ed863090830c7442052438dee05ea7f0c1c914560d447f050598dba021a7f0c49514de490c36f86dd15062a140ca89a91fc2294418785bd0b563e4482c8e869fc33f8424a8a6f24861b7c54181951352148c0e492b6a5771414266853aa56f09cc36e8a8506b628ac2de83010b5606a495b8e1b257306cc2c285810d9d4ade1868e0d14c206cc34585510a9a4ad63488ecaa5670c3c04352439fc21254537835b025617ac9218a85147e4acc955c5bd0b5603447c15243a42629ba7f0c49514fa490c3f292ab150629bc36f835b1fc229841b8868b071a0dec51f86d32567184c53f52aba4861f9424a8a6f032a26a41ad877f13da2982921c1c91456028c24a8a6f0ee24aac36f86dd15062a1428385d508da490a956c1f504254aae38781c914561254537835b010e4aac365851d0a422a0c540819523ba26a41878a50a5570724515849514de0d6c04387370cb64aac4d492ad0a3a4ac60ca8a82a55b0724515849514de0d6c9568a830cb61cdc24a8a6f039228ac04392ab255f06544d452ad8cb61cdc387835b0dbe028c28a817b010e4aac4d4810d021e29443ad8a80a5570ba48d9830f14c2294412d92a983520a12953c5db0a261b02951cf931fe549962899052892b125493252858e721ca2921c42d082a29fa918c31b050d43c620a842c892b0724515834521a6146c53e80a30a06147454390530fba1bdc0bd85db060a1f7c3ac87db0e560724515834507020c740bc8212839307241bf921d0392125493284950392490c9188a8721e220fe330883ea1e32a1c7db87d31f2643c48695243892a07249429242a53b0a1c35587cd8df21f32942ca8505d20dac1a39284a51316f4743528587021d4c7c98840a4f307146c05243839212549218a850b7a0c1494e4f7f8c023dfa921c4952462490c5435231839212541b0923124cb066c5415243892a07240cd8a8321a6146454091f90fa63e4c878520b8bd217842b450f189ca139c1b590f12415486603b80f4a4171b548f1868524f22982901c65b1f6d45fe1b586d4a1e314bc53f48419fe629fa0e4c49514de0d640e48a83032a26a43bf8a6106e214ac285868b0daa1f943ea8841150a2d7c18790f114a228fc7e491ed0dba2a1a5afc087070e1b741968a87200a3edc8fc917e908312540e48a8314de0d640ca89a90efe2984295862510820dec51f860921e216f42d58b5ea1e30dc4174830f17122942420c49514de072454181951352189429583590efe29841b8868b0daa1f9c3a287e5070e3f541748a510b7a0d3412d85ab0dde0ae415d90f103e649923bfc3790efd072624a8a6f06b2072454386df2462147454286cb0cb621045308fe186f20e32420d26b147e182490a868b0da61f9c379808705d248fa0e4c49514de480c28b835506b2072489783870f8a28fc90a8379150a1824530868b0da61f943ea86bf0b964864056915e839312545378fe11352145c1749243150a0724530830914a2198c80285ab0fb21bcc35784d3107f435454041c9892a490c54282e914de480c7f089a906b2210441f82ad0d16482c52885bd0b563b341c190f103f6307c60e8ecb1f76099c1458269044a1a447f68ae50392093a878ca3f037a3b2c8788e4ca48712549198a6ea417145c9054fe19fc248cc5425203892a29bc1ac8935032226a47f08a850dc21f1493591b3147e))) (q (q (ReplayFast.packedGroup 6 0x22f2013c02707c23052013c981176e2f2c0cf8bf7004e038c881875d225a30347e08c14a25b21ac3e7510383422ffc7d1c0550b2246824c0c19f17ee06840ec8bfe90d705d40bb91028ebf08cc5ff40e3803e038c077c57510d616da071c75f01de165c4c08c110816038a4c0c339066205dc2c98599049e034a3afd1ef179503be020803517ee1d7c5db40e3982a2edc1f28bcb01c62f4c0778980937716e4435c63f18611d7e27a84fb03c607643af401f90d6007c6068035176e01045fb84f509f6079c0f181d9183a1d7e6048bff21c2439c262401f97963084435801f04162fdc01e91e8803f13b427f83a3087e2f2c610842710d60ca419c822b003e00f45f183a309da13ec8968c1882a316147d1401f89da13fc1d1843f17963084435801f06520ce41158bf723de2edc0218151176e2fdc0f18c0882a3109c2b78151028a058c60c8bed07ea011c070875f0755054621389bd03b22ffc4dd8bed02a230628f7c03123d305e45f1512d896a127c56650dfa1c21312829c2cd21ad21ae1948339045613fc2768c211796414c21e8bf7041621ac2128c14a0a70ca419c822b10db05d40bb81b5033e154c00e486b82ea05dc435886d00393ff60c0880c9fc71b6415982368eb714841af875a9f470a640d945df8bbe179c2b445c58d6a17142804f838bd6148c24183af16b212cc7c69054971f14ac2858748970f120c25a4b838402094a2f2c50721e117762f285dd0ad12dfe33686730ad12d6e0fa80c116b52d7e2ac854d0cfd2d6e1ba86131f552d662d8831987a2102210bc4f709e21312108c217063208425abc1991687061c49942b7900e063c40e41c9856e072490e449586ee2d7a0e4c2b7092a072490d4b41868a4ab2586cc971c6a07846ff42559ffa0a22128c255065e094255dc5072456414a0e4c2b7092a07240c28abb21a6140c28d8b570a3a2d8428c8b5b0bb6028c1a88b0d0fa61f6c3ee87730dee05ec5ac8531082a125e3a68497085d03b604c80ec961b145c1a881850d7a40149458b0c963f1a1416f4af3817605fa578d12d049d2b2609d81709083147486946058186184c11d42b7892a072442082b70c0a2bc4919835706b618145798b1f171e198c5648b1983520c0474691cb1c052bce1c2854495e3072424a8841056e1814578830f16321f145798fd4963308bc42081c9092a0adc3028af1061e2c645a08947236609943708ac9171e0d445a187d31f2647bc5bd4b439f6e47ec32d8b8696831f145a14b19845e2104578830f055a2dfa578c1c9092a210415b8605246618142a286df0a661dfc9294a038a3a280a563c60303760dec12746058c0a2b1c192832306ae437c92e925f24b6257e1868fc90fa60ddc299895e958f1814563877f1632021c1c682e9061e0d8c1bd818716822bc458e853317112c663bf8b1906f60e0c0c38b4115e22dfe34582f7037a3a3c7218b458b46073a58cc77f070e3f5417490df0696061c5c68b410cc614cc12d81a923d20a12302cac724c20d6c3bf86dd010e47b41c6830f06c6437c931925b069614cc3024acb83aa03ca3d1c1f50f452b1633482869587122c082495f9f264b22302c1f513f50ade24a82b70c0a257a560c0310101251e1ad86df236518163028607056e3f8a302c1c9092a0adc4a38604930b0d6c80c46058c0a2dec3f287d50306254c1bd8fbf130a2aae1ad86df0719251e24a81c9056e18140fa8535128e02f42a286df16f626143f285d306a61f5435f8aa78a0614fa4a3c37704761cbc3f48b7a8c0b060c4a342b7908212540e48605056e2c645658ac3154e18245bd87e50fd21f543e085ab0c621744560851b1f6e3f248fc865b15564a1c5624ac386ee2c645658fe11556198c7db87d325462b0a58cc62506b61b7c8f680d10b7a48dc57a472980c2073215bc729056e2c6259fc1f50baa028c1094b19a3da48dc8f6862525552bd62d58f82856f1ca43028b3f0dbe1f943ea8fbf056e2c6457a42b78efe2d141bd8fe1210e2c84174834b056d2cfe5bf830d0a663e848f18b3e96ff1ca4843923716f70ddc7d14b198a660ddc0fa86090dae1fa4397823b01862e0a394c72906ae0d6c9448b211f7e1f4c7c98fa116311ca61c28728966f16ac80181b121a200f468a81791b4d1ca63128b368c0b18943028729070a2cde2de85ab1d991ca61ad86250e431b8c0434605958e18142e585d30baa1c84174830d24b6061c1b78b7b171a148c2d586cf0cb649f2390d087030e2bc41b981f50a66182436b87e90e5e2dfc11d46058c0a421c1a8926303ea0dcc29986090dae1f943f490130e5e4ada302c605061e0c3486f925b04b6061c5bd81a9069618942de82e90e421ca45c648cd8f9a1aba394cfbf0cc64ac2390c5ab1d8a400c2f881b28c0b03540a2922d05d20c3c18690df24b6096c1a581870146233446785ab03522cdc10b81110e52404c39087390f7e07c40f582850382070c332865f00de1bf43d986050c6148b6843926306a2028c9165235861a421a916d2ad0e4a3e4c7d2c3731f49485e1a581a906020a227ffc46d1ffd48562c081b4a3e7145c2e991f2958f061c56351f3a57a1afa398c23b0e6211427f0c37b1fa93ea61a891dd0cd21c5c3ef92a694071b7c80c4a018a261afa4fdc68b04b61d3c36a49cb838a0c4a4ddc2cd00ca409a420ca01092a) (ReplayFast.packedGroup 6 0x308678786930d361a6478642bf8b020afa258c58309613056020915a94070d6c5014c11880e44ca603c04121813016957820c97ff14ac230928e97fb40f4123822497f70ddc36a4bf586be047c33a82a497e3146c29e42b39f261b4c159874697df0cbc191822697db1b7480e44e3882a14342714be1849e094c045923c97af0d248fd4bd38bea04aa15fc039044206e215ec2bf06360af2258c03f09612f2e6a88d5503b231e2077c17502ee03ba5e2c57d21d52ed61f583f71875260602f80d292cf06145b248e780ae2fc246ec0ad0bed1d7e2f780b28293004c7be40ef833e00e400e406b8006401a034c56b0755009e610802180d6009c91680ef108e007c034806b004e48b40778847003e01840328c1117a600842238c1481df30740f38bf6804f009c5db402180d603bc4738bed182230744c081e70b162fdc1e68581108e1db400f80d717961c0c001802100de23740a48be281df30740f48c0880d701ac0138967108e007c033805f21de30945e98c11003e017c19880650672093406b844b0ebe03ac4aa406b92ce211c00f802706720cc407785970b32164c035824f189d211e01c884692cf009c4b3886c976715d489649678b3203ba436cbff17ee07645db461d90da18745e248b38b5e0722436c86d180e07645fe486d83c2079c5fa461d976a076c5d9444998960f7c62042b7827a05b2013c96718120adc013807112ce0cdc1988bd700b60b7402b8329070e2fb45e9817d0892037c60a444992660bcc498402786620adc02b833900b6093402e800312ce0ca41c39263089202140788847004e305430e88b2908f160411081b488930cc44b38329070e13d415b909709da01cc29f8b56856f0cc44b38329070e13d4276801f005e1124041807f07ae14fc15b8543980a2fba224c01f005e316c435886d0662259c194838702ea13d4276817717f600740d0802717c202042dc8bf10c7e18e42a1903b0892211a5fdc33112ce0ca41c384ed17f6434c602c18522612fee27690d317dd2f5e0ba817700b2007c017886d17ae009c0d0902b003a0e7427a84fb09812f5e02c801f005e0cc44b38329070e05d45fd814300fe46ac5f890ef24c611265eb844918292fee02c801f005e316c435833112ce0ca41c38be10b752fbe41e819b10a52f860ba84f509da05dc03e853f16ae30145fd801d0306214a4b3c4f509f6259c0b28be121be2fba602c19916ad2fbe4b3816509ea13ec5f78c050aea10146164c0597c22fbc1ce902f004d2fee4008183109d2fce6028bfa97e303a400f4bef92ce05948f74be192ce059402e91ee92cf259c5f0805917d92f864b38175003e00bc041886b10da46c4203913f17c2050c168915897c313ec27684b509ea14fc5f88bef17e62f8429c905ca363009c8248bec90db0884436515989ea13ec20284c092cf259c001802f003d2ec684b8bb098b705d40bb921c980b316c0ed8c0492cf259c02e812d23dd259e4b3812d09ea13ec0419159004e10142615159825a05d427a84fb02ee0684870801d073a132a013c0271839259e19c83310b0206dc0da82970442035c00f805700b609345e989672362051c5f1496792ce007a829c16520a645624a1c94301462582944c339065205dc05980b50072089a943c02f01014a1620090c8a4fb13fc2768177016a02c401d8436a05f05d40bb902ea4c74984539818113e149860c981851359497e00180d2a4bb1d841d5525b830e29c2929c06101a5491e0ed8e08a46f060449e517d8a2e491a627c0f5019d239e60e83eb182122ce5eb84498892111c6274847908e22cc0c788e6856f05d40bb81c900f201f400e82b717bb20540c08838856f064c15b4bdb80d245f25ebc4ff09ea13b427d8bdb17ba11145eb4b5796ae066c0c2893ca45b2ffc0f08c1ca4572eec5e251ef89ea13ec26140d7803e2f2c07080d7176e015c5e947ff8fea06143ff4b5796ae25ea623c1c9187b30f48f783dd07e6311a61ecc3b18820f9c61e51efa3de312a90ec5530aaa007290dc1810326065453b51ef87b6316a436c03310d947a61ec81c8a34301f42dd5131830e2302896c63f0b6d18762e0861ca20705d40bb839b006a0072820c8210302214a817c19f006600727fecffd104d30b689884c4983304f40b74c0d8b3216da5decabf030e28a25ddcbbd07ba2eea40dc63b0b3640ba207c59d205d038e2e09080803f007c60e8c1901c61a9460440e39796206c071816723d1038e00f8c1d183230348d081c902ea05dc20780e30039103e1cd839d081d038e00f80e31839303660c801f183a44b45ff90e11859206e60c801f183a05d440d814305a230b240dcc1902ea05dc5f6910310360e6c820801d03422ffa40dc17509da13ec0bb8c0d227e2f8c25a849f0296206c40c801ca27f05d427684fb024a44fc0915041803e30740ba81772082076c5fb51a187f23052881c01f183a440c5ff912d83b607845fb8033176d30b634c8c2ca20713d427d90de937706b41124981809601240238c1117fe44945f648dd83d2079c604918917ed038e0cf81a1004f2fdc0ed8bfe803f2f2c00f84ff02ea13b40bb80e3004e00741cd8c0d182a10e42118c19073630342b0857509da13ec618863f0bee1b0c61484b3093a2372013cc1901c621ac00f857513022edc0138c11080a26ea7e0c84f030a)) (q (ReplayFast.packedGroup 6 0xd2c37753d98a26401296dc25b05de4b6a9dcc61327711b061a786c0a6c3041c143427ba0261bbc13d820ea4f749ec5ce8add0baa2eb293dd3610ba249ea9b0d36115b52f4e1b08bd2a7af0d8419f53d58b0217da9e6c5cb27994f4e3338ba88ca3194433d46578cae122c13853d186c217d49bb8fcea79f17b49e6d3770d914f2e2978a948e674f2c3998b10a7970bf41788b3aa793096c14253c786fa3fe2137c6b304de0cfa9e2c015000e02ca9e1c7e105054f06371926aa77f2d349dec25b04614eee2a78622a773105422d8450a6f3044c9bc53b5a76a2c0c9dbc60715f94ed630492e6a76700bc05953b184d60b829c6c099034e1f949c68224a75f0d641c642318d1608c29d6c65f0cca152a9d5c1130cce0a1a9d4c5970ad108f632d823c8e670bd4584427784fa09dc399820c8de30d2c37853a78c9a2d7c34853a586ea0dc4571427984f208329d1c0bb04991bc638687130e8e1cac18f82750419044608481110de14e86112939f8b024e4a9cec1c5049940be81787daa73709ac19f539983f63f449cbc227272b00e46165393806606da9c8cfc914b10c763e98fc8847b069c1424239847a0c7411c538f8aee16dc2ac867aa71b07cc377538b8af608a27edcfdb0e352b160898ac4a6774cec7e451638b32458a9c4c68509894e1e12d87e50fce1cdc3a286f3050e0aec0a586aaa70b00c409153838a9a19ea9c0c51726ff482494b5161808245829bec7110e720a0a9bdc5770cf54de680482869307145c4c153778456089c9bac03922f14dce99486eaa6e300e401b82a0a6df0dec5f6536d86d63fca9b5cf9322fd4da6129824f00c2423a9a6cadb269a2ae29b3c35f0cea1484367534d8b5631e2810c68b1fd504861dc8121204110fe28f843f09ee12ea620d34d00660a825c2c3d7188127fe4ff84d909a62e124ffca17099e27fa9b2c5770cf215642db536386ae421a9b0c5db17354d7e1e88410a6bb15ec2bb82a6a6b7111c754535989064d5e1d79020a6ab2dac8318b64a6a7068c0d0824ea6a31f04318534f9d12380c1058d0aa69b0a8499881b4a697431c10a53499fe62a5283fc6b520fd4d1e1208d80a68b120c9a1c51f075e12ca9a0c5750b6e4cfe2ab85f8a67b4ce4032824ca6771f4c8f3c52f23cd456e359915aa673094c12693378b3e43ea99ac64d0b7e19e2999cf910dcd4cc6150858505491cc61ba80c10c2614bc22d84150e614cbe1a98213218e1b02996c2a30b022412995c35323f5081e103833ea653148c2f586cea64f3e4c5fd42b386ea1cb4159532580be050a98cc375263108c61b68f930e8208c43a3532383ea0832990c6d90c262b4a98dc51126354c7e2108c40a63b182411d531b821e134c25552f1a5e2083298cd20f15a54ade2d18690994306f495b4c9d83ca3932320c57d0aee1902647cc9d191e0794650531789ca12d298ac4f909d612d2989c52f16d54c263759018a4eb4c24706927519614c2698481e103ce37e22e3c52f0b8d4bc60d392f0a623015c02d824ca4f304e493c428f866a0a3c113530f860a0c1c4fa530d8d620d7486f822709da0a643674fb186da3ec2985ccb91cae076470b53099922076c64d5307878a465401d8224a60b0bdc18389e8a5d316549748690a607181c5b552a386e24a8a980c26505b91d7e3af8224a5ff00bc03f52fd9772302c0f48c1ea5f719e415152f980b2050a97bcc0b180207745dc52f5837a0bdc72152f38cf20aa2978c10705414bbe2ca8690a5db11cc2d48634a5d71fac5fd52e98aa216da973c61317494ade17b92b6a5cb016c8a652e384a609342cf92e180b643ea313cebd1d72189c75d52df997244cc72b52dd8b9610f296dc12f0575407e5a2901f039a019426352d986921af296bc1fb06be17b43678299044d08c611886d2a5ab0c2c15b52d38bde08a2968c5eb0255483e297920ea59f069492352cd884e3b8a94fc4e5253d4b2e35a81ff067d0ace1598236a593015c04052a78e821cb40de82f3254d4b160b9816d00b20202118c31f04620ae2961c17504ce3eea95ec1ad02360a9a94ac66109a64a52831d265239a418a95bcd5b0e52390a957c1a705414aae7f88fb6a54f490411ac31f046914962928500a54b19e4152502f813e1dcc817512d8a3e44b294ec3af0875418e28985db20c50da61b38369148d4a3e2e08226a5170cd4193833922914a1619a8327054549f61348658920b0a8c152803d0369240648089050ad149ee2e98acea48f099c00e523d86ba3eec7e982690ad13df628f83af1efa12ca20bc24f22c6094a103c4170832081a90ec4ed09fe49f421e51b18076104a8a4cfd322920cfa8d5c03922d1461603090e0a2c7018487d515b84d20cfa86fc35d21bd45660d782289cdf39bc9238f66a27f00ec1e2513380b607327e1c1fb06ba009c7e18224a2630c7c11b512d875e10da875c1ad0451437e113828b85160cfa860c2970451418e050902f88b643c280ec1ff0b91401e2e8846f1f2e28027bec4f7086d28062e88a009e1f07ec1134d558c2a185c2b44c7986e249ea2a4c3d90a91316e2959062989f0dd49524bbb8af24a122f2c4570bc92d6e2978b5a8d770c0435d4bb5976a2eea3b2c3e50ec9312e029916289030e642404263833a098a5fdc53317f5310601691848ae30fd42b84c3b86a64a9a616c57b036d) (ReplayFast.packedGroup 6 0xfe460d548b806601740418cbf2752310c60a858722c2132481e811f015a524a61fcc3f27a74ea460f4c3fa92e0ff41ff8c3f29321a4ca4593d318ad5266279839d033e13ac35a84fd067a161c3298c5897834ea45e38bc107f22f0aa4bd49707de305aa4bd3a918aa0fb462e53a9833e15ec9d4513f8d6a1acc1ce913ea92b18ac61353d38d661ac414c93d2a9272f9c0bc8bce892b14cc24a53a98d6a1acc1ce93a8a923109c1d552ef8d664bbaa47cb43269a24f40c2897a8f6f50943db94778302064c53b4c37a8ee30daa46c3e318a542be29f90aea9171a6c34c8c36a913166c31154878d6a1acc0cf839b0b0e15a22b6c56d093a10841d44c398d4a1a6461c54778d36318a92ec4210ade497423e537586b651da8bdc05b22f5262e9ba899d0bb6262a9bac5d50ba6263219bc29926e90cc619b833105b952160eb8e569c6732f40a78c869c4f389c71f849d1c65520e3f287d522f952067ef917ea7db4fb4598547f8c0e2852943c1d7193d32ae65483db19553e2e08384b89e933d247c54cc1a89a4a1a64bd47f192e33040eb8ca2a8ff51fc0f181dd1bfd51fe70e81d91cbd51f60f18e0ea8f7147c2594f79815a08a27a4cf79093a3d22a3cc35b0d9151de36f86caa8eb14647cd50118a2e14ec8088fb6a8e70c3c390547184ca0c2c922546f86b21dfaa36c7c10f554b461ad86dd25a1460e0d48e088bc7178c8c1546b8be219c436754698a6e2f4e3758bd28e9f07d43a78c4ea8cf0ddc0bf519f839e07342a6919ea8cb06c40d980030a9a43ea907c375241d518e2bb8c0ca6a70ce401385cb065208aa8dcc53323712f869a98be0980b0d2c60249fb86e227ea960c34b258151861d9848500392b861b88ae084df05d4137545f830e06544055457a8ae02da66eccc707de3372a2ec1951349516e151861f054151661a986bca8af0054092545586460b82a13c19b284d514e0068003016d45b608a916ca8a332b40ec8e48a89f160c1e2544d801a000c058513f8b4a15a221ac435227d512e81584c0a893079c0ec8e6a840b08142e4544786be1b3aa21c19f2885511693a828b183e2ee489bc1e11801372e6e581791a691216243913684d309a424243f787ee3cc295ec5ed26cd0a3e1ae81ad257a0a3c15054438346089aa20ce85195e078c705543f8b0217faa1ed18d087545b6245916ca60304f4980540fa81e24aaa1dccad03ba3922839c57d20e617faa1cc9050ab219e2a1bc5770af60a8aa1ac12d098550ce0c385370a8e0654489428f86ba0a3a9dcc35f16fe1b3a82fd3b920be039463754319c16392c0ec8caea85f148c21b4c5b8bb6316a1e0c3c1001215a2a16c0ab003944de1339136a85716048d6516d84ce45b2242c66f090950a62bf8644a84f061c41c52cda59a3c0292dc19b24b548161ae9204a84b061c0cd8195134d508e2bf83bca27f15fc89f542184ce0aa2a08c3052821397608d80429bf725e4330897e997f01748bd4c95813a0a46051893685170a441454c9382d60a5c0b84c8f992a32fc64981db03ce323a65fcc9503d2077c6474c93992607846fd4c95992a32fc0eb81e3191d32fe72e81d9197d325670d8dfd03ba325248dc53703360e440ca891aa83f0cd419382a8996332c47218e4d03d2326a658d41f1962077c653541f83c20774743541d80be01849804b438332066c5a152479fa6491c19f541b80ba03caa0cc5590a9a19e297dc19f034a4beaa0bc4d7099a26baa0ac5af0d5d4bee2b3855525f5504e689820b1c15504617b8a5ea81f49944a0540d86da4902998c4cd15154a9699892a4a817003c00181288e4f4ab43938c4ea6a34d443f4423783ea08da5c4c2ed171147ce304835123e5502660a8a87280f434421d54058352385aa01ca330302270a6b7d0690b2635baa00cc4f1fbe28024c1c66313054ff67ef86bea6c3196c9b053fb84b64f6a9f4c60122623b729efc33f058209329e9c5850cf544c689893d3166544c633193e885af0b5c89853b9a0be32b29d2c005000603326cdc03300fd363e6cd8db503b6363a9c8d1cb150e1b1a898c10120d71954138477d8a5e03049dc412b82564d320c4c34d0a221df2095c18906b641ac2a391b3025649ac9d2926b06b646cc9fc93fd0c121a2c7d887e70fd21d14397823b837a0bdc8989240825706241ad854720d647b41ad9391025646cc9fe93f903ea18241b8823a8257172c2ea812b03062a329c8c183146508ee7d887e90e5e1f0411d80df0c6506260c4934ca4db4f7c936534d832e060c53b4fb99f72419a0c4d34d06b249ac04382e927222c141ba8aa3031214cc8d9830f16aa2e245995391810e4d34935906b28060ba42a393f927fa0c3c30493fb037a50049c85403861a151aa00c0bd16f64ffe7d38238a69b41ac2a3808705d20c34187934d03062a8a9a6d3ff14662acc299934ca7ff1aec9fd53fd830629a294cd29924454fee0c18a58a7f3060c523534d8cc64d329fbc30d010d062650f818915454fd609d805702e11bc61768375171109de378827702f54fce0f08e56a7234e449ef87d2a7e3019481453ef83b6335a9f6c1a915b54fae8e58a8721a2301c21fd1bb087d4fa63308b2ca7cf472c54386c8a7cb08cc72b53e386860a1a9f0c3490d7d4f7e1a793bca7bb32bc65883e71955194e2d08652a77715349dd53db83ea)))) (q (q (q (ReplayFast.packedGroup 6 0x1f4405444b979e112c2228d56979f39b42238d58978f2f1c2a9855b0b6d2f3629a84c097930f640e44bc787b20e741cd840903912f0e29a84c29007060c4014ba39d4a381c1058d0e97270dec83c43d997860f5c1ec8b9317452f0e1ec83ed07e60f6c1eb855b0aa60e742dd8f4e978305e46e24bbf832e06143fa4ba3873a0e6c5d18f2b07f23c9a5d1c3e707c23cca5cad45f20810f661eb855b0aa60e741ec8b950b763d5a5cac39d07b20e6c79483ef1e990f661eb855b0aa616ec1cd83d91e620f747ae43d987c60f6479d4b938ab6154c2dd4b8b9d2e0f7c7504b8186164c025becf93241d2dde28b928d22f923ae90788ea95f319848084aef86ae0e324a9c39d07360e8425c84b50cb6139435486850981249622283a891b300bc8d84847951e1ee60c28b66858f0b1c89447818a9a155c2fd47659f221eda329c483262e499a2a4c3530ba6142435f44c98afa1b0c85e44a188ce496a23cc087070e0d6c37143cd9d5a079474143a987b23c8c98f433d8b5616bc5c54159805a0eb2022c51d26e900a60228c530052521c8b0833d186a0a6462b869f0d2a056219ec69d0d4a056662c859518a901160ac8029290e011419e85a31802077c605433d82b2011461c8159186e011619e80450052161c27584f9071e0ea219ec0450052521c2c384f309f2132419e85a309810cf601491950b0e011426481590b4e305419e949522aa304c6008c271836077c2228c0b17460e3c6268c2b09422f9219ec0290b0e0114264948709e613e42cd84c082b301140ac8029290e13cc27c91d9183d056601483a30806522a022c045079a0114609802922c205640cf8587227e169c19e4159805245840ac8299008a2efc5e493a90a922f1a0acc04502b20f369e98c1282b3169c97e40458052521c0ac859925fa00a42c38c4d22c20a645dc86b507361acc0ac9081290e168c2cc8c2f008a31946338be7108e054c3b28bce82b301140149487079a2ee46118c1f108e164c5e68c270eca4bdc8c58be502b2306a1e6cbb90b4e00a419e9160808b11e45dc8029290e01142cd8c150b960cec195822b0f72095e27984f9098101160148c150b960cec195822b0f0201143228257079a194c46c898f01be2f5246cc02917822e0460a84f3015a01f48ca867d142606545d24257805230542e5833b065608ac3dc825718a11ee60148c15080632fc056903c84af172c0148c1506760cac11582570806304a1e6c0570799095e0148c15207a02b465f82568f0300a423c8bc11772101c0e44653888e11145ef456b89e613ac857447980da172c014948708f24f4c32984110ad5194e27984f923b111e603685cb0b4e11e42b5c0290b0e13f427584f9207a463421e92fd066e313489144798b4e01b401491610b0e067c208913f06790ea662684b6867b01b419d833d0666511497e40458c5a18a46334029875201149d4802900da104c816404580520ea49d49137183d00a601480452752304a022c045075300a4609404588f2307c1ce89250d66067c622856b0d3e1a646358c6d008a0ea42d0920a8ad70e7435a84fd067a13cc275819f18be31842c086930ca6318a23cc39d182e249435a86b309d613e40cf84790ad6310c63384210b3a15a42c28c6918ba12cc24e8c5d09e613ac29f8539172d15ae1ce86b50d66067c613859d0ad21614615869f1835152634f8bc288f32ee460b89250a92161431486030b9613ac27c8c0f0c8a30ac2108479183515260198c170c52180c2e589250666067c89f81b5181e19147fc842115f2184c5c94479896612745cc42578066180c5e0833b066645ec9648c0317b2095c1198aef12a602fc51f43a98d6a1ac4a1f40699f461d72014cc170d6a00a403485930c3218f461940698052303c034842108460ea423c88470c762f4223ccc0f00d2108461143a9924a01146328549075101a660f892500d2011401483c717820cec19583a90a920264115847900663fd40da4479984610343168b7c87531ad419d83330c3203442cf824c80d3307c0148479181e24945e086b10ad615245ea8447291a2e543b3901700d20ea40158661189115263dc8bcd180200e41e381e11772015c074949088f300a460785490c4a11e45e08c2317aa15bc98a87b90eba3e8c6004549805218ec6194479809e111c06c8548805300a461343cd81d2423a014c925181e0f1c46c844500522f0491b804518ca18ac2048b80875703a497f40458d6a1ac49ea4029924a303c46c86252926192460788470052108c5e64029981e11144928581183e15ac1e38bc116ee10340148033075606dc80b80448053211c0148bcc808b11142c68bc106661ac43b38781079a11e423a804501aa14dc6cd8fd50dcd524e4928c0f0c8a23662bd84450d6a1ac446c85f7184648de2108629172523662bd8bc10d6a1acc0cf862511b210842118c23108e48da46ccb9316ee23642d88568a9231024040548d809e111c3f153158052524291bc63f17a147662ca84c0a31347647db4c458b0a3112626c03d231131265f291991855311635986b123324c5433c492589fa13ac21c8847086d246e2a39433246e24921c8c391123624940c9897a97832f0460b83e118352f065e08c12987f30fc6248c4507ce3152624c3f907c2313261fcc49291a31725e0c3d7292e30fc5e0948b182e) (ReplayFast.packedGroup 6 0x2400c8519025116e62ae85550342067c3dd8e031c8616e40ec807d194d3c8e0c281830ff93c3e44c85d3112d3a96431866310e520964088663104939b6431810d1019208e41185d3104923ee44c866711f5398619182dc911f1984447498b88b2492a4a7c67522dd2536345896e9293262c4a4894d0ba2253a57cc4cd15f1038e12980e30499366e2b48c870b2610222a9c0290676154c112863b17c1361600680030165356608f94749aaf099418582a49aab143c3a445e38406178a69dc07d01e9343e26783a50a1a12aa65fc5770e7d110e22184450e921f943684c0b83f6408c1268fd11816089264ed0e7224a102210fc2cd2265086610c821f067d1f8e03d807500390f8e1f1847520fa1f8a005c08b006e002a0acc573093e0562643c5c10b3a15a2636c43b180e3822635c135027230ba005c00b1f390f0600583c098d3002ca304c6780164ee2632c00b259d318e005924698c3002c91e4c5f8016452262ec00b25152f860058be081c7002c0714c598016482a62bc00b1aa9315600590248bbb002c2ee4c5180163e0a2efc00b0bbd2dfe0058b7e95cb002c5724c498016422a622c00b210130fe00590548ad3002c2b4401d80160072615c6e30255309e02e90fe984700d41df4b7da29a0b840e64b2796fa1f4a592cfdf17f52ad68e784c286670ccc5928aad0ba22ad2592c5db0ba62c92199cb27156e175459a42579866095c199832b070e15aa609c5750bf124964928c128bf318fc2fc4c1b8302249a60bcbdf2805303e0148bf884af095c6078c1684af095c60f4c17805230065fc81db1801303e12b81c9205a30fa5bcc3e303910fbe1f781c884af30cc12b859709fa13ac27c90f91766436c25984371836305c6118c0f185610841f6849d16f124966008c171846309c4928c0e977300a46008bf903b22ee212bc25709e613e484d92ee9887002c1be81fb04ca090c961817726a64dc400e941d273930e61aa80a323b52f965f28c37977a30d60c28a32842306a41084c2f8016029ca164c259b0a31fc0a38c869817002c2c080e281df002c077801e980705cc161816a97cf2f9c6018d33084234b2601c425084e3cc25f3cf5f1a76108c79e4967a4b6259c5464be5830e066c5144bdf830e06544cf4bd9861645da5eac75b257a1baa5e4c471176b202c6274b9586aa05ea43fc37910fd254e2958c4e921b35949f28eda92030dec7fc48f79caa08cc76c48eb901627b243fc30923011ffe744947d19651eee3dd887f03ae32723a7d04f257514061ba874e873b198c808439b82ca131a005c39d07362f24475800b00fa102a005c7ff0a02002a475c7ff17290f361e68e0891a3033484645538676154a21cc0ad08712306a288e08914f3f7c93248958a36477a43fce4303b63a1a2a1c3590a8521c6186912e90073bfc77183dd1de50e261ab83888feb06a467c456586a615869fe8b7a8ab702640784449976a11222a9c029044d150e5c981d3225d1126224922a8a4f00a419d832b044d14060c381990fe90f6603e80f284eb14ec90387a6801709d400588c0873f116420a91c484eb0dfc2a141b986c217b4364401ba182457a009c45921e1002e0dc827512a6234400585650aa6156c2b08901100616dc2d58da68017154c2ad801b0026002c0918167036e07442db9274837309d4468839d0036002c1cd81b90246059c1ec41b98372234444a8803073e36b42a985650cf619fc1d0c5210dba17b44c241b984ea254c46881b8873f0e6c1d0865b0cc6199c4868bd511ed06e62a9800b037221c443f88951006156c00d801303a206a46fc8d8d037a048c18688a684eb23ac48690590aca154c2ad8561120209d44a9887f11a2186c30488951006006c0058dab1d16048c178946f114d09d6475890d0d62254c43f88d1112a0d3440185610ab6154c00d800b073e15941d0887103722f64480861b06ea18246d58e8b184a384409482750a421d3c293850097b323ac82c890c91d7234444a851712a621fc80287d31f2623aa4a9c95311a222544018bd9121a198c7e487d90e7249ac90b887097b3254c90949838bda3c3a4a9c9530aa6002c46881b7112a0d344018983121a145c3318fc90fb21f7439c86f7242e05ec438809920ed260e44a83010aa6002c0db85610ab6159436e89010b6e16ac4c1912f1c3606a443849838b56200c00d800b061a048c6d349538aa6234444a88030ac2156c2b288a704b60bb4348868b1306243436e89010b6e16ac76548d1972a0d5c3bf80130ab63f840e8887f061e159445381bd0d220bdc3458e6090431b8c1c648178dba1d6a401c8211006205c2d3839d0026002c1cd84090105208640b8bdf0b5e234240bc1070736200c40b84b90cb62084183810d112a2f64486918912a50f661ec840b11a10e26184838897bf0e741cd85a708192f661cd83a10cea2f5629084ba978f19845e84bbf8dd604aa429cfdd17f5200e2a18bbf10a6041c2a985650736200c139811311ee19ec25c480387b2234444a830f10052efe0838bbf11ee044c5e34bd186923f1a5e3c3d911a2214c5e3880390062f3e03e8172978f22541878542977f0e6c1d0883d8a4212d240bc8f7021e20821efc3df0391202e827853a8fff2f241ce839b178e102c2a286e11016060c40b807d0ffd205e0c28181102d202e41e8bbf0326)) (q (ReplayFast.packedGroup 6 0x22aa0c5c43327f6062a2fcc53302460de41b187e50bf2221434586d90c2622322fcc12306f217e40918379101a1f94299812306c64782406c8ab100b1b7c2a245f98a66061c43788191145062e437818b101910ce451818b10250f0632d812306f60de41b185f9008a0f04431886510c221bc2958b888783196c2fc804502460dec1bc8323100a1b3c29083c1086520162fc856702460de42ae86910b96196c022837b06f20c8c21988050d9614841e0c52b0782061c41743c18696199c43c83c1113d20161bc837b0cb6011421983630ac6157436e8383213214ac40288a9110a21dc627834b03ea09ec3f248058d1627b43f4872f100a068443a889703ea23dc98e48058d160bc47474433909e228c43d8433112117e6091837b06f23a942fc88050b960de440e88250a66520c8f148058ace0de42ae869106f6208c487888f0ba62012447c89910ba22ac44185330696096c280482386f20dec2fc881d1046061c65e48258cc62212411c5630aba1b843118646903b198c417481986960f02402ced30cc61a2c44245f991322174455888308670d2c29983c183ea27ea091c3c1024615742aa85bb0b6e1ac42b181a1033e2fe45dc8c330f9e101431e85f912490f06091827d8342067c6008c1e824700240d18011034a005c091835b067e007c6c380b704fa373c1c3830907820c3c04143c18022009c2e584ff09ea13ec00c942f00fa100c0a184c284fb048c00480170022068c0d2835b067e007c05b81a1033e21b4013835b070e13b42e586cf0aaa159c33f801109fe13d42ae942f075e40dc13e816524cd09f600480110105048e2aa856704fa23ec40e8b1f17c60d5c1c283c10cf6048c2ae843310461f3c40285451eea067c0d488191b2e38c482e8e249047172c32588231bb6043478744338246172c412888f0866174c487864b100b15743e784b88867060442e43c191f620745f1835702460e1458f827d0b96158c2ae85550ace19ec402888f09721f3c21983c100fa36542a2864b17e7066409548058aaa159c33d85cb0aba00240cf80171f0e02c403e85bb0c962fcc2e98805112d2fce402889888672f8c1ab881d070a23ec58f827d0aba1f3c2aa85670cf6172c004819f0c9615145f9851f08660f0c7c3807d197a06646ca4bf38aaa159c33d8123033e2fcc7c3890f197a174c0c3885c97e715540048017016201f47cd83c297c7207447d827d0b96155400481a30022159c0d28017067e13ec27684ff003e361c05b84371f46048c33d8be300fa448c1e14be38aaa159c33d85cb09fe004400f84ed0012005c05b84371852048c412855d0342067c3e78bf302ae2f8a7d1c5550012004400c8567034a067c1878083075e04949794b1f903a2c7c1878ffc963f20742aa81a30ace069458f833f0cf63a946144e3b9a3605e46d64123801200640b38122963f0e142aa85670cf63a9476e481d8aba15541c3881d1c7616dc1ab886310e62c7c71dc1a1033e1eea58fc1a10346069404387c50c7a21bc7e4824f0fa614ac4308f9306ea27b436a8b1f10c9207647d838706ae0d0413e81a10346159c0cf87bb010e4dec7d187c50c7a093c40e88990352222e1808e02903b067c0d087bb0aba1f3c2aa85bb0b96002400b85db103a2244445843b016201f471d481d833e06843dd855d0aaa16ec0048017103a01f405886631f0d3e8e0cf81a10f763e762ae85550b6d2076004801902463e7465e881d060604346dc4f9d832a14ac0d081a5104a203c7db81f506ea1f4c4fd8f9310262c7c36a4f879a36082c70948fb91f62222736c1a1033e389e6808c6f03b233e247dc1a3034a23ec19f8dcf833e068443648fb870a0d5c0d08567033e1eec9bd819f034221a43dd855d0aaa16dc3e288c1197a14e464b488f911e23ea64bc19f2881223e331888e84fb009c7e9827d11120e14468c5630aaa06840cf87bb0bf2325a444c1a1033e4c2a434ce131ca6076465b4805833e0a060d48e1284fb009c7e988d106ae15742aa80090032159c0cf827d070a0a04402867b0b761f3c03e85450246373c73684b91032207465e810d0352365a40cc195033e20640d48e26900b009c7e9835711a209f41c28281111220144344e6d90de0654406486990e6155400480190ace19ec331886900fa048c7368dac90d321a42d78f869f07067c70b4f75912238ee0ca881091130d5c1c28dcf00fa22242d78545112213547ba4dcf86ae20440c0882e85030a043fb4d958ff220160cf940485031fe42aa8567033e19ec0d488051c7d09f613e87f906020a0213ec27d0503021c2b185550342067c3dd85f91d1109f60d0819f0f76021c2b1855d0aaa159c2fc937b2342002400c81231b2a067c0aa881104fa0a0471d4d95833e373c6ca815f10213d7e7018ca703b2390a6cacdb71bae09fc6ca4db39c92076c75648d18012005c06a80b101aa004400b88d09b0f002400880170162007a010c1a3034a0d64a218021067d243e44b8663121d32f644886631211201640286630ff132262fa83612885320ea138fc098ff320c0ab815d02be31fa641cc89197a05546414c8982b6054c6d94c7b98f632240a681531b0d322663d8c83028e322263dc15702ba053c63d4ded82b605346f6475f86b200240d1819f002e1d7ca214715a41e1c548334f4f81aa3c8c0cb88389e7b) (ReplayFast.packedGroup 6 0x67c70a43c1878209f600c855d02460d6413e8552878315542b383c10cf601a42ae81a1033e231c30d85bb178e21a403e88388c3701a41e088c70aaa159c33d8bc70342067c2d6ce131ca6076c764455380320e0c01043c180d206840cf83c11f3a49d43fb87f10c36219c03e88c3110e06a445685ad1c190f0603480190dba1b6ca1388bc859344b427b935680d301a41bf884f003101a61bf801900d20a3636d8c8280d30dfc4008019803215742aa8842803322240048011003201fc1e0816700d100662ae8555106616ec444828d104a048c004801900fa0f0403483170eb60492149c17d13610a36146812306b2510c5dc81a1001200440cf883307824c2c034816700fe212c07485530c722432146c55d0aaa06840d1819f00d20f045ee8317062a0a4c6188c3310664c2c859828d0b76101416484c697bb01a40d0819f02ce4c2a3e7c1a1033e381c72381d71d0105660d08e5303ae3a32034cdaf0342067c98588331cae385c2ae85550b761f3c1eb84051d3e3b0c754806902b109d628484d50a52117413a4bd186ea3eaa5e3c663110d20e679188389773068c0cf911302452c365868bb91ce607646714bb983ce076c6514b8983520a22593c8c70bb622ba58fc5d308c214247cc4af590ce028c4574ac5820e12da4c1c305178d249617e8bd0921f06840cf8f5e9213445ca2548fb8a461b3a47bc6490b82192a476c36b1f663fca455c6c3178922a61358ac28bf7157c2fd489988424c7c31491428f93142433187c92009225e0ba8ae526a522468b0843a911f041c0bd488d86fa07ec12690230d661ad42938c450bd23fd2442c37d03f609340e286b106c222145728175273522161b086b106fa07ec9a990431815220e1ba91f291030db495342198052086243dc515187115b61f6856c90f3148ca3548778aee42f243ac53328cd0cee197833a90e715ec9c9427b869609ea13bc35104ed21be178938690cb0df49ef423b86da08ea147c11b051d218e1aa8ac4851700a4145482f83324d32415c36f25b50cee19d8c5c903b0de45f6480f84d604d46c047f986c217d491247f7904a20ba2a9c00900321fdc8f6837b0aa620723fbc7f7101e060441547f791061dfc3fb887710ea4e043fc482586c22092430c0ad25a521765938fc890af1ac49eb484f8bfe1b9a425c5630aaa068c0cf822511ba510a2dcc5b917b9210e2db883383423e0c72b81db1d9920be30d88411905200642086ea8c3715742aa81a1033e186c2db880107061eea400c6b100430084091461b86b60e34400921306f2158c2ae861b0aaa06842b3819f0d2216dc417868b1c8239f40ed8f88905f21dc3048af49003484c2b1855d0c360de444088a9037a068473c861311d91fc605987f109de1ff23f8c0b30fe220140c38800904f0bac12d93e2904b17b4a21482386c2260a40ec37b004120660d0819f19f234040eb8d0a81673d3c05981a3033e0d6c11281228167035400480170162322405948138b5618c2406c5ab100f4d445bd47fb8bfe24223fcc7f9105509f6a218bb304f91fe61ac81a112020deca21802121de09f23fbc30f050117fe0c2834706fe158c2aa81a10012068c2b3819f10ba145c3fb90d321aa151428d90a1109619e442191f90cc21f7437b87f90bfe18fc3fd809902f208941ae8e6f1e7a108c6e147fb834a067c0c4817b105e041c88e47f99086002400b87f9104e02dc2ed80a31a911fe60d1819f1f1e08a4417809903111fde42e85350ac6155400485670dca215c917854117e2212c33c90a10bee210c2e88f488b73064c0c2880689df06140cb87f0886702747364281834a067c150811f25f508ce33e851909dd062e1198e48825f14ac36b41238ace048c1bc855d0d220a040c5837b00220064219830f02861a2c0d08e551bce06f4415812f101d10ce2b3812306f2157434882810d160bdc747428183160a0409143c18342067c70b94851d210a061bc83230aba159c0d2819f0d2210cc1e082a305020e0c76f86951d8510ce1bc85670aba1a440cf8e151c2e0e0c701869d1c150f061bc85670aba1a440d080110032067c1e081db03ae10cc9858e911d9a0c3c86d8143080a131a219c3790aba15540d0819f07061eec2db86e11d063a1429c88a28783159c1bc855d0d22068472b8e550706390c34e8e4a85030c8c0d2819f05460e0c76e418b82460de42aa8567033e0f040c586b70cf610cc4328281110910ce2aa856703161adc33d812306f2157434883c106f6067c219886110ea06a43458e3c886715542b386b70cf606840de868b1cf5062e091837b06f2062c413882f106610cc415428785de1d1c39a8286886706840cf81bd035237e20c5c18b02460de421981830ff510ce091818b08660d8c2dc87f90fee17e634582f104b64f6c3a192408b73159c09183790aba1a440c5843306f6004400b80cb017a1a2c6b1443382460dec430887506f20dec43b855d0ace067c348868b035238520c5c5330782048c1bd837906c6062c430887510ee0d2c12d81a905da0a1439a8f9323c221da143c10d050d062e2fc812306f20d8c0c5880d0866159c2aa85b8901b15542b388990b73011436f922f0cfd062e0c581871121062e299812306f20d8c0c585b91712067ca0288648b73048c1bc836307062e2445586dd060216e2219c87327f6))) (q (q (ReplayFast.packedGroup 6 0x1fde2518399072e1fda3bcc5110ef2128c1cc839706f2214445288338a661a2c3a592ea8ef3128c3bc8fd511251de628884a30cce044c3bc8850905301f41d78412902b122493e477987260e643bc91a88ff71bd43f4920e8ef720ac3a2877a8fef1d3429788e88fe73ee493247f188c214ea3f1c1bd05791dee3f38bfa8ef30e641cb87f6872b14cc1ca839708be1fea398c79702f5128e29a88450ef21dec1cc83970e62128c45a88c50a5e432c3a688c921aa1f4c41444a38e62128c2a290d50dbe1b8447c89111086212a398c535108a1dec39888b50c4a211429a84a311ae232c23487f10a83147436f85408e631de425187308ef3140c3f185408e63181c2978395072e1cc43bc844d08be07223f1c77b0fc61b7c28a88b08fc7145c28a88e28ef721143bd88330fe6238429a90cb11c61f8c86a88da8ef7210441984a30ef61f8c40a477b8c4a0dfc3728833245e1dec472484f8cce129a3f1c4cf0fc520ce25181c8902b2354478877b88be14bc1ca83970ef51fce86a8833109e21343f988f90a6649bc86988fd0a062052427c4a31093133c0e44843899e234a419c7f31066061442c48339066061442648338fc649bc0c2885e8fef14cc3a647f3830a14541b5884907320e5c29787f68953434c85a85448947128c42488410946217c29784a909460e641cb85170e961f745eb90d510991e1622c85c68953128c420885f0a2e20cc3c287f307260e6486a884d0cc247e442587d909a61e2c40484a900fa041c0898173061e20c2412c65b0d7e172c7be4785908a20944198843094648cc471891108de1e12425c51707260e648fc866120e9211628d90d29087145c2518399072e435442691f90fa61d34297884890731b849d74833894620ea414d1f911712096251883b0946212441285b525a220a442285b926de20b2412c4a31092216423284a310b2280c2e58395072e14bc303844d20361ef4319478587320e541cb87f1104a238c470852f0c0e113428b8784904b0e4c1ca839710be216428985d10c0e14bc21490ab08991fc61c9839711e2235c3f888ee90333e3403444a39082128a408cf8d00411dee3bd936c8ff73e843bdc6070ef5128e25187fb0a660e641cb85170e9a1d243e987e510223eda40ac399072e1d343a487d30fca4b64408c69517f5200605d80f28ffb0ba40b944a389461fee29a8aa7030a23242a288f10a620e641cb86e112220ddc3fbd1f11fe5128e0c290d50a8a0e641cb84a311721b8486988f90a06146c299874b11b61f7492444a38a66128a3f8c5d116ed1f8e1c983990cc2143c83a8bd68f9f196c9a24797820e05aa251c50f07260e641cb866109461e5a26fc3572109129e25384df09551d7e0fd832504d6089c7e8803900391cc61cb83990e91186e31a8fe716f517fe25081c88bbf0d141c045dd8a1248244f645b983ea1cc22b4c201012d159e01e8c2c8ac702b494f455d9fe611947f445558aaa043408989fc8aab275c0878b1a8013002444245538012225a005c009001513be00487e28867002463543c18012321a195c0091b350b260048c42851b00246174281801231a213ec00918cd06d60048c58834b002462b41a38012440a0d0c00918a9067e00485dc82b3002462841238012177a059c00916fd01fe0048ae480d3002461f4021801215a200ec0090039006610c81b4802f25d4008c185126d0026004827d002e16e2004c1a1033e1eec00c855d0aaa16dc31f8017034600241828301060e204401088148013005c0048011121e01fc06a81a1033e1eec2ae85550b76101420383d7003216dc31e863f1c063a247418e8b1cfe1f3c222889880433e3c091401780d206840cf828d0f7600642b18555002e008405981231772510c05687f70c7e17da059c0b30042005c0d0819f051a1eec00c855d0aaa159c0d282a10546047c33c85b70b761b7436d807d116e22f42668c968043005c0d0819f051a1eec00c85630aba15540d1856706460ca4195802102b20d741af8867182616ec03e890f11a20bdc593889b0592449c30d886882b30c8c19580210167221c00b81a1033e0a343dd855d0aaa16ec03e8301121d005e0d0819f051a1eec2ae8555002e02cc0ac87fc81670a3400b81a1033e1eec2ae8555016605663af85b681670a3400b80b302b20d7414041598166231c14681a1033e1eec2b3888726f62f1c18081591c3d005e00480170246219c05887fd013a2062146c0190aba155400481a3033e005c13e83c10aa62ecc2dd8f8f051a02c42198407087613bc57a88af1a1a345c2108d1089df0a3427744338782067c0d1855d0032154c5d98f8f051a09f42778009002e02c443384330ff90a360cf855d0aaa0f042a985bb00fa068c00c8bb31f1e3e7413e8009002e03d405b82c9051a17fa164c11f059117fe2aa81a10ace067c33c88690c36066c2ff87fb0cc223ca30dc8c70cc222da2a9c1a1033e186c93a855300fa13ba2a9c19f034249d40b283c1061620942a98e0b03b6392a2a9c3c10616067c0d0927510020594412855d0ace154c34887f08aa715742b3819f03b6377415a86910aa520960d0855d0ace393475c8de310020ad495a4801913a135426788a321aa227a30dc27d07820c2c30d47f18342395472686991c95186e44d855d0342159c348868b0aa63b2c0ed8e548aa7) (ReplayFast.packedGroup 6 0x4d4c1ac828a888714bc22145c1845e3282195c5c10655366e29390de85930d741644d9586c217b43674d878ba24f826b1cf93241e29ca4e9c9d3249227426a4c60b1a913536240879a961f043c5874d498baa18ca38ac3490e29345e1a29066914b066c45247f386921fca4c7c07f01e125561ba861310161b5a452c19513de27244f888a5134d106e4c7860912a9081620d8204876b0ed42c444a383f6128a634c1fb18d2105a680cc211ee1338e0f38e1689970b342654cbd9b663822651c03507892ff681e8bfd044d103688b85990819325e28f83b70969190e0e7927f0b32190a570c68d0d1e2b82600cc01098d322662185b6990f14a49254c8398920892635c1ff251d128e0e284a301de0cfa634c1b70c76089a62ed0a717260b0462e4c0b838e302a633ca990bba2992479c00711e531761bd81fb10ae317430b86e298bb0dec0fd835920fe0cfc30c863b0a4d316601380d70b964a22251c26d038e128a62bc667153d0a2e145822498ab181c4e64ae1858a2b8241ec483107931462ba938a98870f442ca84c6987f4eec0db4c39866a04146244c318822102c2bc9068985f0c4c1c345bf8aa216fa614c30f2729307e115864503fe5222605c68f05c5300624486908c3f1f2c30f86ce97f300d401884b497c70cd40ff82e10d1a00825eed02d239e0b8a5eccab511e122a609f88a8978f382c72581db1d712bfe05e8afe97734e5c1154b8fa8763a0a27cc33f09f241ac2624b7f9c122dfc65d81d91cb12dfe0f1928696ef00d4a274b4f9c122d3c0f281d71cd52d3e77f81db1cb12ce60fd835924b24032593c54d228d13ee27d84f895ff02fc57f4b1f82ea40e258dd1c304512bee32488f70c452bd605e80c1135921f61bd8359214e2e4c43e8ff71fea41fc622487d86f607ec99c90a7001e21f2574c4e711e2487c2604ae58456160411244f989f2195c19f4ae1a5960082214c4150a0e02e47f784288d834ac43604ac987fe0fcc66246f98df21ec2553cb590369253e290894e92232a9c4888a72954f02fc0608a3c93af047c9ac492d8b42165420848e18cee238213ec52304f9113e294841508ae113a492c10726b1244605e8ae8815f0ee4057843a81bb3adc6b280dd1971243e01a87ca92171f5447549038822102c2bc83c491fb02f405f8afa91f3050409f801c8a5b14b454448f5a18a2c543308b0e91e709c42ac90fa91e3139c8ba48ef8b920082475c93b12662f5c4a048e9899a24ea0a4c68f0d1a0522472c36b06ea2b82471d16122f212ca470c3b728f5237e81691a31ff11966244865891b727b459c48d793da2d3a46ac13d17b122de09d88b691a717b47e848d184d6215a467c4cd14e923362828507151521660c38858917b1a2c11d485f85ee503242cc1990a6e523c48d88cd127e14ac45e8941119e07ec8978fe110e24f44174892f126216ac1b889ed0d16096c63c87e70cb6199c3a2893b057206ec42f88591725233e0cc8537291e246c466893f125a254c3f487c10c1216ac4678634917b14dca47891b06b222f2467c461127123361ac88bd1186250245ec77f126227b43f287d523f222f47db893b061e232e7ea865b249d232609e887e918f142429488c58c1614eca368fcc91872fb42f686dd03720cbc113808705324dda45fc89f14e522f649785dd126122e62ee8a66916f04dc00e48b587a6102a458c7a9060216ac8e448af8cce22b64f6868b05e247d2452c37301860e62451c01d09de2b2244fc52908ae4aea3a7c4570e9e483a44cc1bd1131227626191cf0989226e34590a313d9226630993ff241d225e1ad877e8bf715442fd48939fee469a444c5330de1221e1638833034a093a07fc01501fe4642442c1a50c8d1c2e26786670d5d09e6809834306ce07d413c93da80031c2c000487d9fee09c2433c52b11d5217e0fd8359201a08942c08c4d22c212e242ccd85211d21463008d4c909b3f7c7d0484b86aa145c2e8902f1401210e1d2842a90770d746ab47a19f7e431c3d048358b560c0435748338d66410a418c10500390e2e1c593ac82230e2c0884001871600023cdc38b0f351ece1c587b28a970e2c2a5479987161e62416c4d90b521ab2412c37b06b207ec880912e8c1f183c368858f08991fee12d940c8efb1fec3be482186a62c7a40fc8250d7920261bd88208fef198c49247cf8b56485c18088cc894b47342f244a3836a1d7a1ccc61308ae48421cbd1fb07273f7c4f6438b872606540cd81870a160e641cb883b101214ac5c7874b0fca1f744f688350716217c1aa8fc91f6e47ec418865b109a0d5ca38438b8726061c0ca8809033620ec1cc8397171e1f944f68835061a0de41ad838b210e1b74416895310b10e562d9864a8727128c42884a30726061445f439389460e4c47a87f70a2e242c252881f10a214cc1ca887d0a06253c449835b0de2210a1cac4a30fee145c485851511be4b44481839311ea0d6c252881f10a214cc843877f05d223a445283950b56233c3e78c788fef128c3fb88a5072e0e6441988508fef0e5c1cc84a3094a207c42885330e961fac3fb87d3072623d418682b7023e224c7e4890b06b6421c8d9887d0dba313c48148438efe22923c3c30926c51de604c92dc872b128c968839512051296251818110a10e4e2518779103e043c288839307321fdc3c384d30949)) (q (ReplayFast.packedGroup 6 0x410486a904f201a0dac2da8c3b20862f5c3e98f9324c214bc8f286d50dae2694342860306fa379e7fc9023038a031c29a853f11e2139c09f84c100fe00746f3902ca09f43542da8c3b20862f5c3e98f93241e4982821c185135d4106812821920820d149378c3b24ca1f7c3ac836b207d41060c2899ea07f0c141c050398a6610a2812c4a904311e1620a86070f0910b622c84150ab610b2806c185134126960c289a49fd3267c051801313593c3e0c289aa9087143420a8455108530ee0c289b494131824453c41508b240ba214c61301862f4210cc21912350ac61588874843326c43db82191e1e229c504851308521edc5048513114e27a494b87e50faa40144ef87e90e5e1f9c3a2870f0fd61a2c1bb8533046a273c1bd81fb225e0a2c04c8a1106aa47e48be8fb702f6105450b85cb0cb6041c3a58d9b08fe13b425b423585ee06f43f1885f02fa08d2214c35913620de47c8838713be0d3c80287d30fba3e4c37b8b7b0c06284430989cf03f62b9404c80a917c210a40bd48a794121edc4e188a713be198c61d87d90e720d4c7f4831f06024aa27f4c5db0a26028c9974f0f943e1edc10c8bed06f227a434589b10a660d8c9b789cf1e1e22f436c4f0f8f6e08649b790b0857b041c8ff4293a5e205ea10cc91b0f6e3fbc1ac8a1d141240941bd81fb225e0ba428a8a11082a11641498a1f0ba20d5492480270fb21f6c39c8773002602640bc900d051608944ef81a71e1e0862149d12f05d2287429786071fd21f9c3f487450dea114405d8b93001206ec4f4868b05260af2812ca1d1412284422c9024a05f030c2e35025943a273c508852f06ea182c36b8ffd8fd21f047e648bd8fd21cbc3f3874511793fbe50e8a091386175428a80a31422004c3b78f931fd33e844d84fe7863e08fa7eed36b0e193f4e0f98f48914f3e444f488a7252d3f1e32a92b682630d344fd4001800204c27e1c6df24253f0631884251f993cce1b086cf26ce4dda66bcf331eba0fd466b4fb9a06e0aaca0d48d183f60df446849d593e6044c4ea4fab8826165c2054fa38602433a7cecc7913cd245604f80a3122931563048c549f3310543c245438a86429a5b1d47f14412b9e573920f16c53e3601b94569f17080473c423d844e08f43674f898612453a7c3c2011e913ac63588243059213b496b4ea586f2219423c4e6f9d621eaa3cfc5d50f3d14b6294852c9ca702847374c87a7ce385a5c4c353072d2be61d1840a914b0c0c1a58b888853041c454433780fe234a050d425114a061c0ca833710b2244c4cf80a1085226cc2ea8c86885310a49b789b48853418c4d64337832a061c452842915f20cdc0c38195136606540c3899f0baa028c643c9ad0f3f11b429585070c0e17943b787711f261e9c3df8fd90a761a64317433783f60d6c4d9846d0a560dec2838c870a76505c26b9213225e120c290879f201a089c19b86ce8f3f14842e586c3004e12dc259885707661e7a643c7a51f2627b44d280090176321c30389ac95f3061c0ca842915f2267c4da89b30a921f6c3b985d1014617944d64af9914a1e1e29b93c0885322949b788a5032a061c4da8429133e49943ed87730bb6378c05185e4885314ac729850706b226b41aa8af9135e1e1c4d289ed0bba1f944d1870f0ee21f5414584291f6e02641d1865b1f1605ea3c3c355225e0d641bd85070f0e3a9457289a300fe02647e488a91f071f7408392429eeb1e045d94f718352383a7a7ca350bb62a92740c6071d013d261be90849a93028c49546178c2e352273dc4571cf53cf64338a6c9e47031c064801c9e1f096414144a38052128a643c7a52036321c6f14eb18f8218da752c507038a0504064824d04a20cd430182e701e61a1403981c909ae119c3684e818176321a73ed01b131509ee39b901304f64b02071d2c3261a172c2f980271f86456c03f80c901c539ee2368a969cf303c4079802f016d2b960fd903f26a62b9401488869043182c4104e6f832a39ba11bc36d037a08da452c195114a39be0c389aa914b39ac4528187032a26cc30489530fd21f042368fcc9cdb284c50a8355280122964528e6b832a061c4d04c5b830e268a452c195114a316c36e808717da0cbc7258537182e07d45f683790a56061c4d2835113f6268c40b89af0e9e26b2725c6dd06b606e42f6822b066e089a723c4670391390e22b886698b7391c0ca8e430a6e305c48d8e4b030e26d44d28c5b135d39660fe80d29c8f06547238e59030e26bc4da8393934a0e4c8fc4e599c8e065442c8e4b830e26d44d2835513da1f943ea8fb70cb6392c729c4571359392e4f687e50ee21c3c4d68507082a0e6405d80f1013210ac0bd83a31f15391e0ca8e43914a3e442838187134626d480287d31f26483c4d64e4189aa14ea405c45712a91b46295880b0da1305660a91bb096938f60cc89409c630dd49fd4e25865e2fb270fca8f08c22a226f3c07901e9378e0ca89ac9b9f17a48ac49a990ce28ea26bc4d509ae26a20c5ceb1031635726e1c9c524ca28826d9c5d10baa271a6d7c5d10baa28da6a4c5b10c9132863038a4293fb135c26a84cd13f923ce22c8d488c3f00fc30f489b800623ca1ccc375073116061b8889a8033160400c4c8788ae321a26fc37909bd0b4e16993f091a70d8446943ab80ae0eaa62cc0d518b10a2e89781fb06f6) (q (ReplayFast.packedGroup 6 0x45144de89aa9393400c5088607228a26aa4e0c91916110c0e1778302937f172c47d49b991e6277a3a8c181148d004e60b8fef0ea2204c2ea8181152a29a47d785150146004a3dfc53313f51d461dc87bf1fde0d6c35888130baa16ac3a880bb137226f63038181152926e64038631152a1ef42978e7c91e7060452c481383022a323a8c0271f163a92009c75100251c9e3938fb10fca1fa471887c1164623cc594472796122d245a6834b0146175439347bf937228cc52c8a47151a0d2c0fa85d50c1206a410790130f7e204a4dcc1811fdd248e80987bf0c6121be43786d48773248c12e8523104e0ee498185cb101a29da491c8272606209c53b8b11157e2dec3f287371372248c5b749b9904e1bac588825d0a462afc2418c152809248e0898667242d1c9e2978726922f0d4459f47b3a012485a384ce87236e380a181c3031611184630493b68c1b14bc3098f930e5a3f8c3a3454b8cea4d1221ec2031ff50ee61af930886cf10ec21e83b908320072037c3d700dd0bae88582e685670d1c523836b152a0a4e1828fb3241d09e603e817084ef1084741423d8e6e08f43774261987e191211ec1f30479097e0c282fd0686291c83387531f26483c54a4231a3ba044c9be404d986a01340c2836b068a29a4345903f0ea63e4c9e5917e809b0864026834704622f941b5830501461454358818514b20d7c185903f05d630247e9423197ca0bf40518515068e0dac0c281a9207e1d5438790130e6e47740bd8c051536041c32d85211f3501360268185148d067681f8fc5242d013613b804d15720d1c17a854a809b09dc13c829305ea028c0fa83470d16345c3a987550e8208c41599013033a098412f86110c1a2d042ec87b30e12220402687e285272c241af80a303ea0d1c28a8367122e0ba45a6920f0fca1c3c80982930ddd245e68b87531f26483c5a642eb8ea61d543a3870f20260a4e12c829284f309dc13c8ab905d6096c1a182310ea6419a13cc27704f11b260d0816a84f30d0c17e8d170ea63e4c90793be84ef086413b8c35030a028c0fa83470a2a0d9c52c835f04ca0c2c81f87550e1e404c1494277986a14541b381f5014609dc13c87551a2d09e61a3870f04f205ea2a5d0670ea63e4c98c438b878e104212ec6c912cd0446088854b0716097414246c9922e29dc364891716ea2dcc1aa85d10a264c0c2b049178d9206145508aa30a26361c48b87d28d93209c4dc892314ee14cc1bb81fb06c22dcc37585ab137a2cec34582f717f631e43f3865b0de61b2c36486ad0a4217cc5b79307093a3d1c8868f4a937b002405d878516d5248e575931316e618242d58c4f0fd21f044918634937329dc5b98abf0baa16ac9818806935706a4708492388b22daa490c609123322f47d84827904e06141a3830506d624641c0491f8d864cb248cc753122f3e4c9b68a94922b32242de491384721cb43de8fcc914f0d349d54851869a0624333937890972d7c8224827830a2a822dcc0710039132e2659009031108f61b0823c8997044c265450d8eb20bf42ef4115822a046c00e44cb8cce209a24bc5ab1f8110b60518abe8433086424b801b0a1a10b442885b9114e1b8491784cb0cc2244c8f6926b06ae212a489c42d10a21b8406789231ac916e69b785b50b71214621686e1245e14d44908541114e244c265866123f21f4c7c9920f252e245c48c926b1f22212e05a891510a110b6286842d100a229c2e88513123e060c42589ac923f244c4908355123d2696178926c92472bd44e680bf134116e60c189a1135a16e44cf491f8c0e1582453c929030626d22b2c6091179143648f81831355132e4d78183124510b685489268037125c10c923300350cae309902e85a7269407a401b892e086400d85350a82288450590d5143214344d985331426105419591f90fa63e4c3a6920f16f62fec8f2847f13a2180c34289eb06f644bc48090a705a6237c265432b944227146e187d31f2647944f58f911f52278200dc49704320cac4d58805141a28147d087e50e1e1f5421689bd22fa172c7db865b06aa145c3309005140e2764a3a82bd003510b64028a0d1f421f943ea85d306a61afc2878bd68657086424b8565100a229c0fd835921aa0b4c0e48bfd0656172c2e88fd1142a26d450d80991f421d44421432b84ae0724453912f05d207ec935837b06b2009c216833f0656180c3038901135a283c16085330b5219847ce432b885a144c0e48469139226e47fa89af219243642d486611ecd0b4e86a81fb225e0dec1ac853521a6139c27584ed067e0b4c4808ff51fee4c1c1958fd11b36089c05481b685a70b041698fc7098915964028db321aa10b428985650a260d5450087d30fb61f747c987730dee3fa47d08bfb137e1a2c8ee89e71f22276a2b2c9af141e15944e0442d96c628544da8a1b082a11647d083770a1a1f942e38771017610b24e4c5131e6a0e944d789b986aa1582453c8a7136a26b44d083550a5e5002453cc550a660ddc5bd87e50faa274c4538e6c934b514c04580d28acb181c2b24497976226944f79025043249bc4fb835521aa27cc24b91fb13721f4c7c989f123ca483c4f289c906fa269c5bd8bfb0c061a146f344978bb6028c86a89f30a2a1984932887b0fa61f6c3b989f1082a14bc24b49a5976226947874bd7a1aa281a4d2c219204a) (ReplayFast.packedGroup 6 0xd4428a817b046a253c5b74235820e2d9428a842d0ee22dac20a88430e922d74249849900fa1ff43554213838a29dca3b8b6506a205641af801b04262bac185826511aa04f434281eb17f6041c3f2870f0bf5084e00d815906a20d7c185826516ca04f40f58107064217ea0f5cc4102d1071617787b6833b3e9c11b4159850e004c0ac8ab3033a1b741ad808717da47b43bf8a3305d20d8c5548ab9037a14cc12d868b05721d143f39320833b2f940acc287002606742908159038a1b741ad92d117da47b44c2877f14b22c8c1b18adf0b962c243458212838b056452c8159030a2c420acc19d0a420a1c00981590dba0d6c04392d117da47b44c2877f0d960ba41b1865b038a096c1a5868b0bf22bdc28a80a303524f2439a873d0e821bdc15d817b025a041c0b5883d00fa01dc3e541c58dba14844c285cb069629a457181f50352083c392872d0c0a2d320acc159033a1ccc29083110352120c60a8e0282b308d40ce82870026056457581eb0bd606a417e81c5180e501a17ec5210d8e191c338866b034907162f5852105fa10cc321836700e203240e292750c7a094217ece090bd610ec94e8b6b076e2d742d78e0d219243e47088445174507ae0ac823515d606745b2851501460c040f542118746196c25c420d818e2e0a0f5cb6514ee2dac20a848d041a004c143821103d5083660391cb237612e20f5c1a916ca0df41a58e0f1c2e380c67c85d90b9e514c17e871f0e4a1cd41068c0503e612040dd90e103d61a4c70a4481849a093c074863d24e90bf629988bb1f261d345fd86870d1204f43cd8ddd01f61202108c1a90b962a1c1088e170e4a1b0c31f8f931c2638343498bfa82b3004c0ce834b0a420dac17e88ff030a06a481f848302b21d5c60a8a830e46382c70485af07f607c247fc28705df05141774235860208d453b853303ea10a45b548fb864a3982321c26b094f045c93b42359a2e1d4c7c9920f030a2a520cec2870026067436e835b010e4b445f691ed0efe0ba41b184a7161229645918adf0d1606f410985cb28f2190c9d38e54842707d40518351042608d439247438dde1d0c42f48279cae2d1476f44a7894e2bdc5718b010146207612d8850894f129c12d8e310d161d0ca0644a7969220745a8419d833a2c440c28a58833b0a1c00988270bd606745b786670226485c39e87750dee062404c843b01ea0e8c03e84a71057133c5ae419d86d60d2c0c28a9b0cce044c0ce4827828a0bbc5b78b65103b199c8ee81130f651c9e39c921686431c347c9920f16d50bbe0268966850f305c39380130f6e4b441ad86dd05de1484365865b137208641a5825b06e247b43a881f5050d0bbe968835b0dba26e41b8821906960bbc12d91ed0d161d440fa874706421cd44538a9a8e4f004c3db92d104322744009881d0f6d0d9e14683668bf710b428a817a8027004c55080130e4e2d4c4138b73105617ec3458fe116060dd429988fb25ce1b6211ac72d0e8208d247dcb5316064b9c45e460586ea181244bc181154120ae0098b3115b64fb43938b531542096c1b8868b06020d2c47f853317f627ec3f287e703f207dc39b8745050a0a0c15d82b90cca0146028811183860442393c013104e2dcc44b85fb80262a84009818114390ee63bd8aa08643096c190882a8027004c1dc835b0bf61c9c2d5877f1572421c1748ad30a5e181c7d7902118f21fa422c865b0f822b3c4df86308e4f0ee42fd835b00261dfc9098fe10e4e181c5948b4d03521a2c48b88fb236e4ba470a48fb965216ac8018ec52396175447d8b90922f06a454390031c2a206e2ca8bb28e4f0ee42fd835b00261dfc7f08727103616f48db914500fa26ac7088ecf196a17540ec8b231ca2518c47d481b8b563b1c7fa8ff703663fb48018ecb0d162c22393c5ab0b961c9c3188b0916524a8c3de4781a1a2455c0754727950e26ac87790028bf7004c1dc835b0e4e0c3c8c98387065a26f42fd8ae30b560bdc3458e871d1e50dc88645fb8772004c393830f232618241ad8087070e0cb448f85ab0bf623ec33980d11d163b1c2de8c0d00fa39440ee8cb48bf716ac2b285fb1246245a393c01307721e0418689bd0772004c3c0830d05d20d6c3938adf069606a42d58a4710360e0c643481b95c61a2c40d8ade8e4f0ee40098781061a1c9c4908b088e4f0ee40098781061a0d6c06886111356472c54388fb0e4d1e0600983b906b61dfc4de89c115be1e044e649c18c1227044ecc301139b06a42d58708937b2aa44908ab89037096c2998c7917f627ec32d86670fca07cc580873709f6148456282828f032b7c1788ae28bf715942ea8aa912322ae22b2caf712322d2223bc7812281004e00983b906b603542b2908724263e4417485fb0a4616ac4e689d10d16206c23b88fb2222443c2f8ced31d6a18a476c44778b7a0f5c20f85f121de2ecc8868c0d0b2e3ad476c8e551d4e181c23b481b93a21a2c765881b11f6196c63c85332795206e40d89bd1d8d27362d589b113d20ddc299868b18f21b5432d87e9288e1f042e586310c0e28422fdcc171fde204c4e885d50b561a2c2fd8f7525d23b4a2fdcec51d961e042fd86908acb27344e989b1139e27a42b28fa493a72744490875093a3060453449cd87723e44009c013182d272614680f080270ee400989b90a460d6c95c89c92006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b2466b423d87da0fe41fd8cc88477337466a41cb946606a452c41b9800a497a00dc07900e60072009d1311e49001e00980070476006a071c0a921d501065be82dc800f010400983610d62006c00381fb26c60dec07140078372006c009800704fa274c44b41b980823e4400d40b38d62002412180c90aa501060038145137202cc00d804100264dbc003830313a2204c12d83710d160ee43bd8a951fe61e143f380bb0e8a4a045c940b3802601040fd80090192154c1b088d100fe08947e88069a73e03d2020c01b000e0514020806913721b7400981b90742001c0a293a7024e0c0c0038013021a274434582711b7501a600388f30082004c003836106061d441ba810d069a2744409818104b64ef428a8aa10e1a1cd47d8817b271a0a0a020c01300360de402086dd275d01060038751102606045508609152a11647fe920e8037486c003c01306c2001c2f6801b015a3f3c43092271fa20cbc0ff917100824af40598299231a16c48aa8c1f0c06167c2ce8f6300d201f420840699422273c4f488bd241d01060038013003621842f69171008245e47e7401b8026001c1b088c30026006c0038069257a072c41188d31d62465404c825d16ca2dbc59d8a7716d61a2c8b68337047a2d7442193270edd0976009801b0396001c4698099104601a495e91951d62061454a8a69151a2a6c297868b22fe1f948b68771066e210c541823d80e222d20e5c23d15d60dd40e58b3b0d1606f45b5852f0c261b643f387e90e8a1cbc53b885f01863f9a0e5c013003608f45758375000e01a45b285ed0616097414781cb014a2dac20a86130186171c22a916d11462d720e5c013000e01a400d85ed06160a3c1b0822b1b9e0cbc185813d22da2e045f181cb189108f60c282b282b305c414d816a80d3004c00385ed00d2208c0d381c50e660564290825f16222cec53b868b069a0dc412d823d17f5097e00380131b2a196c0c28a69152a296429783430d164f243f0917e82b3004c0348007038a234c04c8159030a296453484cb1535071600480c9066e154c46840698026001c2f6806911ca071414981f304be2bac5888b3b069a1a2c12d874284bf061412f41c584be01a40c281c5050d01a612e82b10026001c2f6829303fe14846ca8069003614cc1bb818515d62d945b584150186184c90785c70fd2115437a8b5d08a601f42d8838a8563004c00d825f030a2c445b28b6f0cce044c1438099014a04e40c487110f16343c5ae807d01e605aca0580d2850f004c00d818516222dbc089866706020d345b280070bda08a40d382890e7a1dd46878d3b16b908f611e87e484bf097c53b4139827204d403f425f84be296212ec2b314ed001e12e8007002608ee2fa80ad04523f3c8af838f01e9001e009825d06c2006c3bf800724d60e34043832f061e4f34190400780260d8412e801b0efe001c7f0830f1faa0cb4197836317ea03441438f8f232a0ac411d8aa1174a2c0c5cd84150c26030c17b85c71e3a1084775423b8d16184436987e70de61a2c17b85ab047648fc77586ad093a2c02143c3610b9617cc36193070546088406882b1050e2a845d28b031736105430980c305ee171c69384231dd50a1e14382ef148d0ac61588b5284771fa439787e70e8a08ea158cb4914d22b8c30485ab0c36201c2108e991ade3a6a003c01306c2097400d877f000e02a41db82b103f60dec11381b705fb15347fa841685630edc009809906c21dfc158842d05fa0dc4308868b0da61f9438785330b560bdc63c865b0d9e14842148adf03122c02214c53306e21bc4214442d969229a45718b4d06ee2822214cb2314122ca21dbc01306c21dfc35885cb0436009c190837b10ae21f406480e900fe040658f810102d50c8615882ef14d20bf654a8a59148e14bc37842ef8c222032149c5211e65001e009836104ba006c3bf9353000e004c1b08293045607cc068801306c2097400d877f05fa2a845a982ef16610bf61438a4715c62b7c177c53302610a1e30882868527097400d801306c21dfc14982b195422c0c5a9888916610a4e308801306c21dfc1498af7148e2bf45718adf0a660ddc7cc8131017607cc9d080ea85271844068801306c21dfc143c2870c223e943f487c10aca125c68c4287923229a212ec01317a6097213ec6dd010e09c67128e4a838b02640accb3b16de1ccc40e8b10800f07ec1bd8b3910ae001c44d82711fee2402026c7cd0e15004e009804d25a230dc0ac835f009a004c994866d0ce6196c2f592d10f6e09f453b835116d6071459d868b17f61f943f387e90fd61bcc397871d047e2bac0d286450b4e0bdc354423f86ee07d430980c30dde0ac411f41c580260134968815916d614cc185813d038a2bac0fa842884fb004c026815906be4ca433686730cb617ac9b3834506d6061454d8a95050e291c0d285e30c8a09f42d385b115060c1426786af24e240fa143c36b068a0a4a0e2c35f265219b433985eb034a302c2f1827c809b07140268235828a305a026c1c5159e0564009801b0426013455f42138dba4aca0e2c01302b2071436e92b30432205c10981811535084e1a88013038a056436e92b304320e24288810f13a2204c0c0921306e2028c3a8817b03ea1c343068a94838b07141098b3b14ee1edc345836f0a661b543f386f30fca1c3c5b28159085a) (ReplayFast.packedGroup 6 0x149608d807b02e5107620e85248acb0e4c5a1454b868a40fa26bc0970bf50e4e0c3875b04e602841ab90871f22517426b936f1ca615941c988671bc612ac22e81c887270e4c28444d784e61d6c0508357210e14dc8f686e305d23e440c3868928ba394c3b794170a96135a3b7c9ed0fce1bcc2d5868b0d591d6e1398fe101411d467ef91f88e9f0664495419d8a6e1b8c55291b30c120674536474383ea18245e48bd1085a072239ec19912751cce92d85ff157517ce04b846301920a3490c801c86bf0d7c358830b0c2e17ca392c5d508da39bc29d44ff946e47e4518420789fe081a150c11505410a8e15180290c2d1c2e8fc8a748ddf027c04e8a2c8d4f445c87d85990821168e88b85a321f5185e13292790c2e0452343d4370b75185e0bb8f868c0b16bc353433780f605ba053d2d1066d025e10080c70832029c04b45fb803603cc07a80c9051917e688b92e10b47168c26344aba68a0a6c9ac449186f611e21cbcecd19c632e21caccb927e63b32131d4371209085675b935b1ac9048e30b8123072a221209dcc01098504be0fd835d1375048624181208143098c2ce813b025e061c20f80a1061e141c1ab859d042a084c1c3832d0a560e5c08f8bcf054a072432d8467095613548084397883e02841099193061e14ac2fc8507072e2a4c22b895509aa072403e901f171d0e5e1aa8491072e29922fcca9f0e9e2a6210ac41f01420c3c28383570b3a21642fd8e3d06ea06641aa892b281e07d405182150fb904be0c3812f0bf1085637b888f042917e620f85f9014104be20f80a1061e0d5c4a7838706c639ec2958675025e1fa43f587c10f1a4aec7e68a9c842b49941a985db042917ee20f8213014104ee0c3813a88c703cc0788071051904ee13183570b3a1a1c187813b08c617ec1098a911f220e1c531832d13da1f943ea8fb723f2196c9228a8a8bf70c3c29b8a8f12a61fac3c687210a56253c4668e1f266214ea231c30f06ae118c1098f91070e1b34196832f0392489c2fd850b0c0a12aa2fdc11f0bf518163028a2f14ca2e2454944ab8c0a2a620cec375033a04ba231c50b08c607242558a970c0b135434944ab8a56181426a8bb488c70c3c366413b8276066449b413b89564b4471e8859061e118c241851f023e275c7da816d17f204ec0404463833224e4474846289572164377894f0a160664495893911d212aa378c199127d1bbe71e8199125624fc41089388b7301dc2dc46cd979e01f469d80f30d8f002c0b8468784c6167434385651ca64b442848f910a161b1a2b2ce53282e159426b46c78a56394c1c98195135a483c4aa83550fca11743ea881f03910e4e0ca8393135d14260ca89b488c714ac284920f12aa1f9423187d512564cac49d46878d0e1a240ca8537135a182c371923a8d572a5c349c52908ba2552343c6870d1306544d9468786ea14ac4a987eb0f1a06544d6846117fe4aec2e59367135d19d63098609152d12ae295895516b6118449f42158fa61f6c3a3872b04b24abc10a44918a0e115c20a920f12aa1f943ea8d5509223eda131c187033612ac5388e530b3a098c53d8675023e4b5452f8a7308ae407c0de8e488ceb29c453a91f90fba1e3445f426394e2394c4a7852b14ea1d3c53940f98f3203e4131467383ea20fa11fd20f0fca1fa43f5872f0e3a08fa255c187095519be08f92d48c1b030c05e899089571834255859c874302b469d83a08957066c255466d81ea03c402b80828c37133451844ab895614dc53d87b70c36120c08f89d72246072432d84d50a5629cc22e90108c3712ac53d8a7523f2358c3e9461181e248e407a44ab83360d7c994865b0bd64d9c53a852b119e14141ba86110dae50943f287e70fd62d0c3c486f30f1a4aec539845d14de01f425582e90616247452f44aba2da05cc0b88107023604ec45b84ab051a10641d1900e8c23184c539460d8b3a066c306818714f118363068611030e14e4a12853714f6233c26a83550392275c4b386cd14e518460c38a7b14e6178c463460da84a253c3068187119d18360c3852b0a1629cc2f188c48c0b11842388a7e8bc729e42308a728b3b16740c38a388b3b39ac2ce85e3030e0c3c1ab877f14763f541968355072e27b452287e5023e1f5490182a48bf731047da45f98a6e51ca2e3c51f1f35167673585e30b3a061c525459d8426061c2e3859d232628ea2cec50b0b3a219a2f9c265027a07aa2f1c187033628f22e3ca4b099a253c522459f861604f434782e30b4a131a2ceca4908c2290a2b2c51f075e120c9a28b5911c219bc0918810899724444a844998ab24e0a24bc09f013a2ab2240c7bb22ae32c2219c1bd104d10b605d83d888530be448e42bd8a3e44b41d7929d09ee0af425d43b98a521174720420789fa081a1dbc52b0c1217547ff43a1815a17bca1e88608717121408c810322450dce22b853a868700bc85f433786be19d49b9875a864302b42f7889110c10c0e28b834b01460b7493287d30fba1d1c37b8a6085df0dcc93442dd8bb6028c9a59264856701dc0b38830856307d481c4255a44619a40898254851f38245438c6c850f04d49d8425f84be326471b81e11c0108ee11e823a84e30c9489a425f84be076c0f38ca484bf39dc0ec8ce484bb097412f81e503ae39ca12fce3503be37fa12ecf131c3a076c72f423d847a)) (q (ReplayFast.packedGroup 6 0x11b418681a906023862236c52b0a0a219c2368743148113fe03e85488223063c1ad8291210e1dfc17481110a1613fa088c52b0696215453581a904b627b4345813106e21f843f287e703ee07e433287370e8a0a0c15c81c1022113fe0268291031e0d6c290835f25721dfc84384ff08ef13540e4807d0a92400c8a2847713563dc430385d51511152643c83af1f5616dc20944ff8a560ba427f876f0a0b1c9453144ff812e204c1dbc5bd20050a461af8a5b031e01341db8a5d0a921f6c3e085d30a160a443538548876f148428587b314b613fc2ce85eb0c120dd43f483b70f82294c282853909aa18d40e485a7105114162f587eb0f1a181452d44ff8a560d6c843877f05d229342d589ed0d1631e43f387e90cb61bcc3e086cf0d5a172c148c5390c6d01360268291030e28c2148c187009a0d7c51286670c3614141a681130e9e0a4427f87d90fba1bcc37b817b013203d403e81c90cd30c04a0a429186be28940c7835b0efe22b4513404d809a0a440c3873c85230a441af804d0fe21ecc91187d90e7219a408992168f9f19d46504291830e066402687cf031e4b4405a86dd052223a46a0480b86be1b423e7c199030e01341af88e9125e24fc33381130f9d1fc60c38e3c8de3061c37847c9a8263aea3d9c1870da3066449746c78d8e05ca338c07d0d8e2f3a169c07d05a60f62026c1870ce201340c786d109aa2a0403e834b0f6609e40b582e9061a041c533825b13da06a49e147b3825a04f42c08a668da313340264671809a0d7c26686708d4f1f743c686058fe229522f1ce471575094e03086a6809b178c0c786d106f204f418682790efe0d0419282e10d0a061c1af82530392013418087c8809b013454f425394ba295c52882530cc21f6437986048f3f0d2c0d48301242e0a14083825915851b462f1818706be1b441a8879f0352413412a88b88bc7063c1af835b0bc64dbc36e877f27ce19aea02859d030e2934219c68b0865178e0c3850b031e0d6c1af85e30cd6142c186813d210e09e43d98a9d0f9a29123d9c7b30f9a013454247cd8a562f240e447b3947e0136089804c8cd70d7c0c7850b0bc61ecc54e8a670d1619aa3d9c667115e29ac08987b30fe229923d9c7a70e6e485a2f1c35b14b61ecc2f18a4c8f6714ac186813d210e16745e4827914a1178e34585e28f3f2a7c4578a6c8da3297452b8b89149919c60c38a568cd71b4454945e38da229522b2c3010352301225dc57d0cf5013633383010b5e013490b44a5869606a495f442b86be289451b8275145d0e660d48a5c86e70c041424253a3f629720c7cb4304a602ec0cd850b06be201c0c3818f24b614dc5f280a30a960dcc22b852b0732129451e877b018e032429081a10856072403e84bb02d604f452f442b88ae10541dc87a50f4e1d343b8847f08560e8c25a437390221c3c3d388cf06e5063e295835f030e152c2b2818f0ef6178c0c3819b147a0d7c42e88068bc71dec5a188070be604d42ee85fe831f15940c78b43030e142c0cd85e30392117426a886712aa297c3218a3c8acb0d7c0c38565100e2d0c33381130a6e2f94406845d039234ec04c87b30311190e2f98135826a190a2f5ca5b12a6167225dc58110ce04b436487cc84a72d0c0c382530a6e2f941af88070696208c92d819b0a5628f405181f50262297c2a585071016483c26a87e5027a0724387807d0e61094e411853717ca0d7c403834b0336063c40e818707b2072492d85070a5629cc0518415094a1dec29084d5077217ec3d287a706fa1d34387877108fe05ec05c8107074612ec338866b034a094412981c7067512962ed84a524c9178e03e83af1f56147c2f588191ef914b626a880a8a1b29f42968a910eb60e7626a839c831f061c0c78a2914f2178c286925b0a96028c3cf45e3831e142c53c8a290a56178c92d85d508da028c29d87a70ee220822f1c18f0bc5204e03e83af26b2102c1e981a08a1b14e4409418f831e1e6c1af88070a6e2f942a5836b1fe614343f6481d830e208c1af88070a6e2f943e6881c90470d7c403853717ca2034a0481a90a72382a410c5e50a95178e2f188128fe314a43f8481da4b6142c2b291dd0e1e1e9c2a583738a520dca40bc52b0bc614ea3f0c9ed0fc24f22409c35f101920460c48564901b201c29b8be52812460a403c19b030e293a1d9c18714a9010e1d984b92396010a3fec6dd0ff91606178825b0b01106e20d86130c0e25623fec35b23651ec6180923e8f334a8c3e946d188c2181c3684393861a11e21afc50b06be0e4ca12475b88ce1174544435f84e60d7c05045ff8336297a2b2c19b14e9152e0cd8a7286bf0d7c2b2916d0be50d7e0c38565072614ac29b8be506be0ba41858733039217fc26a854a8e6701f407980f50192031c35380b7007219bea1885391181152e2d7853b0f521ec437987590d5a152c3458a5e8a970dac2a545fb94be390c539435f830e159429b839317ca17ec1af866f027a1b9c3e681711e220c1403e8a7b0a561cca2fdc5650f32072426a85fb0eb51e668b6807d0a4a1e6445147cd8336233a3cdc19b14f11e6606380f28bf7041c1c985ff0a6e2f942fd852b013214ec3d3870f06a205ea3bdc19b14f51dd619d85c88bf70e4c2b281870eb6046c2fd817101d6031c45b475b8aca0e4c0c381730bf701f4a0885ff1df9) (ReplayFast.packedGroup 6 0x199c26688b1113d002602180b90012066c527835d009a29ec29b86e70166297c4f687e50faa45f4076c5cb087e3f42059c30b18660b22026c043017200240cd8a4f03f6142c29b87f9016629c45ea88cf0bf500260cd800914f63f243ee86f7014e01f402690ed102101360cd800914f6177452f8fc90fba1bdc1a68135014e02e403e850b027a05ac083811d02f63c8c07640098336010c05c850b001229d44678667115a17fc0e28a79102e1ddc0264009808602e40cd8361014e01f429b852108ce1bac80c85cb004e09cc0048a5f06220422004c1fb06fa002442b80c701920684601446783f61432227c0ad1a750e7695d86f9114d09f673d80f5015a387a0cec12d0d9102e60c380430172029c03e80f301ea0294069925300c601f407980f5082219c4614866e817302e405088068173010c053807d01ea02b407980bb0086029404c819b014e01f413e8981033a1c343898f9320361dcc57380b911b509f604c819b00fa010c09c819d0e1a1c4c7c9901b0ee62b9c2a580b9889e02e41e38af8833b0d342858730814f0724021819d014e14dc13e8359073a20221d0c043225e0ba43b7439d808607ec3fc8fe128de14ac28584d5030e0e7423888670a76298c52687a70f1214a422e8a66873b29ac2338a8e84fb14ac0ce80a70a16135413e847110ce14ec3d387d5073a010c0cd81870ef6297c7e4870b1f6e201c08f865b10750e76285852b0a761e9480d8867014e013635b80430336061c0268a5f00123a04539427d830e1e6a0cec19d014e010ca37818709aa142c23686ab1491067605384d50a16066c0c38a790f9a28f2053c1c90086095c285819b030e09f40538419033a51bc7f08a4d08ce294a0ceca71100e135428f85fa814f010c05381870a1609cc190875b033a061c0cd8a7b0a5612841ce427d808609f420c818709aa1674021875b0a5a51bc1d08a8908ce29921d0c52b0a16255213ec0a7030e010c285827306421d6c296819da8de0674295850b09aa14ec3d287a71f261f547e488d6814f14dc02180a7030e066c285827d26de071453884d50bf5029e1d080a7064109f6021827d0a5b14ac0c3819b0a1629cc51e852d14e114a608983a5109d11de1ec80c90aa601f407a80a91e4607ec1ac946f23da0dec23b863b0a4e141e080833e88ef0dec0fd8901082e445c2d8841088cf119c28384768a3f0c2c164450d8bda0a4a23bc4d510cd10662f783a1015a11dc7b480f101ea106492a45058a9e42e223bc5ef10c20b4c0569172821304242c0445d83f60dec9358fe128de148414985cb0d86009c42b887d0cae031c06481a1096d115e1e39434887f02940fd812f22da01fc45b807119263e3a215c30b0c2d0ee60c3868886cf147c1b34255869a095216ec35305b90ece1be8af0872b1bc4836436d86da19ca169c321281106b60d6889a859727f44ff412f815204ba148c59d15bd028613980a0850b0df444341b386c24f3a0ccc2cb15c1063e2728ae881ff05d407f41518a5e183a098c6070ab9044615685c0809b14dc4b38187033629eca348043808604c40c7804d022201f41ec80f50ce20c3439982d2822304440e48043030e10aa098c1870e9d04460c3818f06b60134021835f028a2894285874f145a28bc22b84150a5206640e48131146a181c08887e70fd21fac3a286f50f8211340a88a2704b60bc42c0868b06e20ae42c887ad01f61d2a088cfaf241e04420ccc043031e28bc294804d145a115c28584d50772255443387ab1446289c3e0936f02a10446513923514450136021818706be063c026874f022228ac512850b145e09d41dc845d146e1e943d592d11f261f040a889ed144d054651a835b061a421c3e78fcc82634dbc169411187b234ec04588128087061c0214109825a05c2021c0430212202c1a5804d0a16044433190050fb21ce40cc83010352485c1428107063e0b749ac89368223010c0988e3c8213010c08484d506be010c36881110a1638f433190050fb21bcc3344111808604440c7835f06b61b7496893e7016a32540d48cfe8213066449a404386be0134084807d031e0f6407a867100860c34129866e8213072426a835f009a04c4285848d02a206cc29584d506a21d6c286853b0146178c3d287a70f52216c54c8f9320361c3c3b886f30b5e0c0420a817b0bca1abc307874d0212173c2ec865f1a9906ce2958a5d0bc6294a0a8c04d0a160d7c0a8818f009a04c4285835f03660c3409a85f305222a643318b188523135413a8693149506ce633819d89aa09d422e8f3c82a30ecc26a869308ba167443385f3026a2932098c18f022201341af835b0dba14849b7877f010e1b2c0a8866a808706c486891bb00850446026818f0522044437886bb0fe20d6c1af8521257206a40ce85391c11044609881110522063c55285370dc64fdc2ee8a6a826304c4088835f0a6e1b8c21f91b722ae46d41ca4131831e04c4193832302220d7c29b86e327ee10fc0d994651fea093a21fd40505210ede6038151150e434421f419d8352382a098c1110522063c29b88090d76067452541118522063c026835f06b6148408883b7149214ac0fa813114d60c3495c81a9060211dc27fc07d21f911de54285bd0b5e386a236c52b08e22f244d443b782220134290818f06b60a441af92b908ee0d6c1db84ff0a16))) (q (q (ReplayFast.packedGroup 6 0x158e1f8880c895f0fcc257900b09b50da652d818516261a242b18544801300241b4481780124ed2003c009000d086600482189027002461543e380120f8a408c00912990cf6004833c901b002492e480b801244c2404c00924f5201e00493048ff7002498747f9801222823f8c00913611fb600489c28fc3002448347cf801225ba3e6c00912ad1ece0048aa88f5b002452347ab8012273a3d4c00916091e9e00489988f4b00245d6479d80122e723cdc00917211e36004898889b7002426d447d801211f223dc00908f51e260048ae28f0f0024584477d80122d223bdc00916751de60048b548eef00244c9477180122e5a3b7c00915351d6e0048a168eb300245a8474f80122dba3a6c00916011d2e0048ba88e870024546473d801229a2399c00914b11cc60048a768e4b00245504713801224f2385c00913e91be60048b748de300245b246d180122dca367c00915651b260048b228d6700244b246ab8012277a353c00916591a4e0048b108d130024598467b80122cca33ac00913d119ce0048a1c8ce3002450f466f8012252a335c009157119a60048adc8cbf0024519465980122b4a31bc009159d18d60048ad688eb002423a461b80122e9a30bc0091749183e0048ba08c1b00245a646058012266a2ffc00915ed17ee0048b028bdb002457e45eb80122baa2f2c0091735178e0048b528bbf002450845dd80122a522ecc0091651173e0048aa28b8300245c6459d80122c722b1c009166214cc36f8b350a6a06044f0856321a62cbc27391f90fa63e4c8f18bfb25362c2a2c0c2870251158e00490d51661047628c81a1023915766e68d9d03b636422a5ce771c6e075c78b453b9e12076c72d4539801208640c9818124c629c422c8a788a6f180432c44cf811603a49d944a3832610b222bc5cb0bd2009c2514453885a060c4bf442d801210b45b08b750a6a1ebc5b4845316e20e94267853b0a6d114e00490d516e910b6004842d21a62dd2216ca7b0a7229ec2168bfb0d0a1a2c478813d167910b60048b7500fa29ec5b6851b16d2105428c8b7109ca139c3f2870f08a62bb407a83d90132022c36380c903122c5408a842c88a71fac38e87e90dea14c4061861305de115c22945498aea265a29bcf310a6e41440bc8dc88a7711545b64539830227da0cec07d07b202ec06480c7033a05fa216c30b167a14e45b0807d02d604b434583710a5e1b543f5871d14f610b443a4539883e2dc41eb83a5099e16bc22a8f3120963d7229bcf31232e34ca296c6b30d6a0082295c32322b914a66ad80db194d148e00493f88a1700245238a6914b22694551450980124d22280c1cb04a910e628d843888e3158c5f8446d9e46263c03880f288c301fc07a43fd9bee05f46bf418d91ea258c0c683f787ee295c3308a5c87ef198c62b43b9996e036c6b0439d873a34046108f170d3a3e121cec65b0f3a30847b986a31e310d867f987ed0eb2177a13dc009157e4d545ba423d801220ac5b7423b847608f413d8cd707e23cea13dc3fd07ed004e0048601002509d60048abf03522c420e5c0090395081e004830506022c420cdd25922bd065631f8bb8830f19ec2f49376825700249f440eb8012291c0758a8c823b459489141098c0e26aa050c6ed014103ae3be8a94817f0bc49de40bd80122efa059c009016502e600480bf017a2bf2059c1a915710286004812b12f5010e5b580098012061c0598109014202e46f180eb023a0c845ef81951346010c1aa86b70a16142433182750fb21f740e487390dee11b40bc9216821300240848bdf0772061c0ca80b3014203ac08e89a30d76010a084c0b301d6010c35b878681d70024a1240b38012065408480430d6e061c28589a10a521422050c0092865010e00494330172010c29b87b725a20d82021c009008650cc1b080b903362f7c29b87b7023a11c4291835b030e0ee495c81a91c1211846f1404380120654084834d286602e40c385370f6e0d844d083b906b6148c1ba852b12a61f94809804317be07d42808e3104b251741bc820701660c0413d87792645010e0ca85370f6e04241a680a1017202b47e785f501d6457c32d8f79073a0ba40d387e08013010c004885886bf01ec0b8411d817204741af45298fa63e4c9078de28a1b1b740d9c213036507f691886d481d70de41ad80ad0bea3f3c1c387f91ef20e3c0fe917924be03aa284d0051369135654e936d152513369ac93612689128e0fd837d10660694250c1fb06fa20cc7fc81c7094606d41134477a0761912233c94108ce292a21fcaff087d11c60ca8c5a88db061c0bd8189124a26ba233c0c1017a2a6222ec313010d06ce9d7832f036510fe306895a874306a449542ed85da1fea118c34b035208c21cec18728b90d860c3850884fb0c94a2a423184b60bb411840b3816606a44cf41c5837a37e20e1c9d5021a2c3a0cdc0ad0bea0d847e8411d815a0a2a084c187016503ee02c80f28173002472940b38142268a053c7d50e1e0d548be817b0b9602648af404d8cea1f3c5244009830e010c053807d017200247f0847704fa44bc174844f06b247b4a3783d7028a14dc371845d009a293452d8a57099a0e82026c52b0a16013412d839d13da2a745458a930fca1f9c3f4868b0b020dc430384150e921d1437a80fb057211340e187ac809b299c5328a6314d6) (ReplayFast.packedGroup 6 0x20d41b4866323ee044c6d648359f221adc300830d024e145c464884d1f221adc300830d024e23443ec86f30302295c1fb810d0d7620d45f58be91462053c4128d8a91a33f24467c18114ad21364d789dd200a213450748c9919223364228218919319840878dac918f035c7b841b18362434401980f48f03126486d46978aa631720a0c37d059a050409f824d172608044e48e7887670b841868f911396032417542e1a10e0df419282e106b6021c34b83b30f02173c09e88c5830219c23c0c6e1154a04f48e343b38d2e0ecc3c09087064e47ac05d837d064a0b840968087225e3e4446286e10cc63f243e9871910ea2c6451a48c58f02421c193837d064a0b848f580bb076644bc38dc12d0cc63f243e987d90e321ce443a865f242e043409e87f08d2f0ecc3c09087064e47ac05d837d064a0b84096835b225e3e4434b871b1fb621d238dc71b11871aec517471b8c0e18942d5866306023c549c78f208d2f125430383011d1512564ec8ad487671e04843832723d602ec1be832505c204b41ad80871f221a5c37083690766297424a8b2a87673e4404386970dc20da43c0912f0766071c38d8a2514aa181c2d585d31d8e4504767471b9f22021c34b86e106d21e04843832723d602ec1be832505c204b4897871b155e125624a8fa08e373e4404386970dc20da43c09087064e47ac05d837d064a3efc3e987191f2646e234bc781210e0c9c8f580bb06fa0c94170812d06b644bc1068f910cf61ccc36788750e361c743ea87eb1f6e45f49328bfb0d2e202c2e586c927d64d3c05588f88f031e0404348bb8cf6174c1b4478186fa421c19282df05c209243c08097117522fe0c08732917703cc078802f11f11e067c8837d210e0c9416f824906b21e041ad88bb117e1b84461914503c9230e843832506b60d641be88bf0dc20b8446288c300bd231606b88c3830204f410c41e59d12383c0f28ec4917f0df4843832506b20d6c46188bb05c2202445f48c38c7a3b0245fce89027a0c1c10c48bd86fa49ca45dc63b0bf90bae1be82ea91730274051878c916b04341b448b18dce202c7bf48af832219d2257c49f095d22b658684250291004e3738012910b205c0688884914b16dc7d585bc91473c0c4518f1d0c5a3c52451cf03114618ac78948a38c523c0a0a4ce0928924fbc64f406780ce052417348a18bba1eb43058724913f06040c98a708abb139c8b2453b8aba055c0aa853b1c3115762ae815f1b1d226e3728bf0900722440e48803084a108468e48978326060453c48919dd23c042118d24873f17441cf92488a1f143c4c1488f86163062274c4e9210521fe376833d1ed61b443cdc79b0391211e08f82b68f731534a1c47a7830208622f2c5e523aa08622f2c8470bca0da43d3887e8bcb2a3c2f2837f0f7117962f28b67100a2e7c547853521a6139c7e4938106ee14cc3e98b4b1f2604f49c486d490ff17945a5888f173221fc4028b9e911f43542f2487fa3f21f4c7c99297151d1e9e7c888468f4b001c3d244a7894e24fa2a0c6850739129e0c089270f4e41c42a08535100a26749c08fc912e21f4c1bc830d027a0adc7c98171094e2fea2a0d06f12fa150443f87e50faa1e9c022899d06d206048fc89271ab2265243fc87f06d115064be83690a8221fe5fd86850d1625c443f813d183515063d385350cb61f943ea85411f6e2672443c6e315dd22163748eda8f37117c234879a90fb31040b943ff87fe32ac65743ff97160fd41f48e9287d74f741f58ea107fe3a8a1f5c3e907d63ae243cc545216a14fa3ccc7991f7d21b62de86ed1d991176577845c90d700ec07a48678a5e48a2430c669000e19ba253c68500620a1c82342a384ca0a8c9504137826e129a42dc53510b31b845f848578cc61984558485583061cf2427c1830e65204e0c1865e8d83060c0e5461d8856453a224c5170d8110360c187428653060c2ee43099f2e45f20eac4d30851068e2a6933e81df059c88340d79b5e28b42e98a9080bf3d3c547401f80c205d4194837b00be3c8c06488e7003e0e1c01b828d04322ebc9928309059a01aa02fc0270b960ce419480d7044e03bc02f806323dd035e0bb80cd00c2009c2e58329289a246c501861d01ae009c2e5921d129101ae4368813000603ba030c40d061a01ac19c837b0346093c20b8061222e21ac2cc801f0076311a0d1c84f00d6068c2de833d1839068e035840d06f60ca41c6830d03aa468c0e4830f0c7a30f40d184488c3b1b848f644498c3a4584224484f89ea13b429f41a380ae068a206c37b06520e1a035c32906f60e1c0ba817709de0c340358f230192007c077803b10da103487d406b861e05d40bb84ef00d60074030881390da30b49168bb68beb07ec1ac85f5000e489c9e045f5909e1c4c42a85f51025213e0fd83590bde4b4411385cf034e213c39988559fc2246a427c3550cc63f243ec8739257e1cf4438891a8beb3f3c2fa835903f64dda421c6850d16232439e483f800e173c13985170a1520f633188a49077176439980c3052120c600386ec9057173c0c286f8904f0bdc3bd46d18e4a061436847d7964e1f5a411d41921b520862f581bd0ef520762458ac318720c94113481987da3d0a0c5c18b215a17ea159c16505650026004880d86924a420e8c07103a11a2605685ef08750f0e20380350785)) (q (ReplayFast.packedGroup 6 0x93c193838d21aa20d2124c37b0b363fd47fb91df0a5a0e1462f41fd849a10f412841418c4a02ac1bd814106b207ec89788bd059e154c1278ff50331050608e830101561a140a0811c8397043443d414182822fec7ec88c28283198c3f386f3247d04767c8814101f6047418689a305d20dec5558a5d01561a141aa929521aa295a0b4d0d501f50506055811d061a03ec1bd8aab0d0a3e440a08bfb0fca1f540c089e31f7e48cc1b44141823a0c347c8814103f605a20a0c11d061a03ec1bd8f91028220e40b4c181136d0506055811d059e0dec126801f049e166c162830d1f220dec7fa8ff7030214b462f8359136d047607d837b155602ac3428f91225e0e1c3e28341064e0da445e814102d2072c55b8bfb0fca1f545008fb7155a196c42b80970239072e1b4868517f61f0c1b486850b562cac7f5845f0d9a2c820a0cf9101f61f141b4837b225e2aac0558685028205a652e8a251f7e1f4c7c98fd914a905067c880fb0f8a0da4897837b155602ac342818113c609244db40fb81f602ac3428f9103961ccc5fd87e50faa05a4161946f028208620b4c0fb1f2202ac342873317f61f943ea917d0b963edc32d91f90d4e1f9c379870f0a2e0d540b482bd0b3a16bc35684d90c861aaa0e5c2c102d203ec7c8834f03fa0c8416381cb0cc63f2412a87d90ede1ce4144810d0c861fc2163c0ab0d0a2fec3f287d51f9203ea0fec0fb01561a140fe88530e8507f607d93d901f60d3c0b480ab0d0a1f4c3ec8f930e720b1ca37821917f61774331810d0a5e07f2163c7d31f2602ac34282c717f6197a163c16901f602ac3428f910fa63e4c3318bfb0bb60d3c0e58449063e0b72161c6cf24ca1b22160c2c1076e03ea160c0fb000e3e4437193f706720ed2135c8bb0d9d096631e86e282d30ba489780fb01561a147c8816906021ccc3678bfb0fca1f5499592650d4e190c36441699f2205a2124cb251f7d05a618083070d5503ee07d8f91000e19ec12483590cd206a40558169059e222a0b4c0070b9e0604338830d027a43da07dc24906b2001c7c8867b015646dc8dd91570b9e05a407d8cb082d30b6c16781690ce20bfc6124249800e1dfc12440fb861a2312055c0fb05c2001c055830d049319c409fc1810b9d03ee07d813f06f62aac170830d1f22092452e89b5154a043441c81b1146e0e6486a8601024e0fdc6cb424985c20c341bd8aab027e03ec29a81811442216410c40fb85c20dec555813f061a3e4407d81b121a6146c10c8181041b18942fe8a5d118e28da07dc0fb0aa6434c275882511e10806300812707ee37520e9cec50c523b1a09fd0d5040103ee06480fb0765048e28e800681570b8410082590a2e0c347c8837d015602ec09f8123071a49ac19281d304321aac3f6820d05a6198c80281a905ce1f6471f81c704921ce4320879f0c92135c2dd41d3815604fc091926b05c20c347c884bd028104fe06480bb05c2080428b8355061a3e441be833503f6090417381d3027e172c35f84bd041b1c6c355413f827e0d9a0e9c2190a0205067e488be82470b841c280ab003e080412c830d1f220df44198123059a0b0c127833f0c7618f40d284fd0052095c293912d07620502091c2e1070a02ac00f837d1066031c064820104b2145c1aa830d1f22048c0e9824f038e0b1c12b852d0b6619142e585e70a021afa0e9c2e104020964055801f0192031c1c28123061a3e441be82490c7618f40d282e7036209ac79183670776050628092030b11048e1be84a108ae09243af82e681570b841be8141076602ac34b93ae81570b84100825902820bac16083b30a2e0d541868f9106fa074c1c6832723d6185410680f101e60264055828d0106121c09181052296041c32d92ab02f50836280917d1f6e172c32d914b188a03cc32585b32271074e170820102820bac16083b3061a0df420e81d3041a39e2280c219097b0d5428b87dd0dee0a143ec8739117e305c0bc883c850b0a140bd41d3870a03cc0bb81d309e6438a20ec51706aa03c4079809901560a340418487020a041c0bd87170fbe207a12ccf91061a1adc37183b704b20ce60c088bf06721c921dbc6b727810ed635586730d761fb219cc6bb182d096610c86ab0fda0edca02420184b208047c886b705c21804186812706720ed40868dda876b1adc3008ddb021e233a19cc2591f221adc165c18107ed09661008f9105c20c3410c88950d6e1804093880b0d5648343ad42019f221adc1708601061a049c174837d070a21344058fb70fb21ce410086ab0eb60954089886303522fa45f5825920b61fb2100c2e1109a3e4435b880b1f6e1f6437983850c020c3409382e906fa0b2c10084d702ea09ac1da833f030222fc0fd85010edd080610081750672007c0bb88bd131d080617086b7109a1b8c7c8830d024e180440583b5070a0df410081fb15ca22f419f826b00fd0ed65f58285821a22fa0bbc177003e39e2100cf9105c221340d886b70dc60ba4186860110163edc3ec86f3070a0b2c1be820110ca0b1c19f8285049e09ac2d9863b076a3c8a100cf9105c221340d886b705d20c34300880b1f6e1f64379812705960df419a8201040639e412082e7097a1074081801b10d112f645488f9097a006c07a803b08150b2e09382cb0d5e37442d78554909b0b8441ac6e11f221adc300830d024e) (q (ReplayFast.packedGroup 6 0x2fec34284c684c30884616826080d30d6492b822b00d208920e5c5b90916072a13fc27f00a20d648d9800723da021c18782b305221eb43c493810f510ace043830f000e0d648d982b305061de2159c359071a0d8c043830f23da001c8d982b30b9e222433d42b385761ccc28b82b285774e0441f42b38d16269494b85d910761f9c3f481bd0c261d143978fe710bd0a0e3c3885d0c1909fe1ac91b323da148c2198854817f1a2c1b882f104b63e4c3a080bf0e8e1b4c15c87ad03e62b1a028c713291e246c13f87cf06de0a0c30280510d620d6c312881117f61f943f387370e8a1bcc15987cd06f63f541c386b305d248fc1a6825b0f7e229c32d82b903e61ddc0dd84fb0a42093c12684b700c2224c19f42b3850609fc02889210f9d0a0e1aa851704fe1f3c48d948f0e264dfc94b86b30fca0d5c18787d523f21af4465877684ff246ca478713061a0de47c883870d660c941ad860506f2257a133d2c717f506be2f481af0cee481212ac3571f1109262ec81a90cb104360868368848b145c1cf42318086084e0c285dc841f04f4346826d21c614da0fcc68b0ef507de1a48353177906ce084816900a206cc0fb821925a2065c38541f78366014408481f9041e14340fb420f905e083c0f280d5016a1b741ad93e70d8233e2107c213105d07e608481b325a207de4178050817302e43d680c10bb9079606a81e4836701440cec1830b9d01460d9882b036601443f387790d162fec2e74051836605a433887790c0a083c33d8109033a19a42e787e10e721d14252866504b60bc40d4834b05060dbc299868b13f60ae415d81f703f20142107c109033a19a47f087a90b9e186c1a8823e833b0d6430d852f0d1606741878fe11faa1ea419785cf0c262fec91380c30fd21fac3ce86f50e3a105422882ef08aa04b413c85c0833b19ec178825b06421a2c1b8861b0a5e0d6410787a906f607ec2e78bfb0fca1f9c3f587370e8a1c7445382b905761d2c0dd812d033a093446f8bfd018e03240d08652841f1a2c1b8861b0a5e184c36c87e70e8a0bb20d9c1690212001c844820f0dba06cc00390890426001c33792d10f1a0d6c36e87cf0d660d2c45c81a904621ddc29089850d96172c32d92bf0e761cac956936f0f99083e0038b5683cb027c45c863682d306042e78181000e06443894109821205a41ca417780fa0f541cd41698f4a05dc0b485e30e4a1b44187938106d106ae1a981ab0bae083a0bbc6d102ee12442fd417782ee1c94061861682ef05dc392822f02d2178c5bd87e90fd61cbc38e823910ea03441578e8a82ef08bc40b416982d21b441bc847882d31b4418681098ce606043924105866a4d1a07dc04323ca1dea041c10501f603d40bb8083020a43542a280f501f605dc10c837b1556180410686e10bfa02ac01a80330b7a0c4c1c38327090207940b493370666042417f88030bc905de055837b26220c9c6174105a1aa0dec555854501f6180437080f5015634ec03c80f10626049c7918387064a0c9c2ae81050a6a242412791451fee3fb41ce40fb9fc20d5c9b1820d06f62aac2a286e101ea435405580f102ee031c0648249003601e429a855d0a7e13ac631824501f6130c81384c10b7e4cd48d6941e81f708642fe8403088203ec8138255215a189c0ab8da70c5a36a207dc267020a0a5c10c85fd01f609562f28be70302134c54e40fb843242b4313868301f60954269818114610956105814f1bc909262ae808321ae14d444e420da25e07ec2a286e106f62aac05582fd04920c4c106828b0d6a2374293424984920dec05581fb0a8a1b8417e835921aa3f8469d807d089e02a407993071e4606dc129840b04de089c1e0824e849307ec055837b04ae08347f082490403080497142498a8a095c1068fe106f602ac0fd86e105fa44bc1ac90d501e6007c46f833f0cae09240b582d71799092658f8c4d233a0892106c37b015607ec2a286e105fa44bc86a8aab06264b0c097828b024a3c8c0568be125c64cf410c8997175e366a100c07701d22ce20fecc0d1201072e03882b282d340d481b414186f602ac22e411d829a3212084c8a3215a03ec13f8ec90c5a3b4207dd1511c1902ae1bd80fb0156042408e8aab1f221f1486a8601021a0c04746410d8cc6199c5d540ab81f602ac1bd82cf021a0d6441c8ff917263fd400f8198821b0c3407d8109021a151437091d31389043607d810d0282146c91980ab058a0b3c07d837b04a9050608e810d0cc60c3408482190282072c2f24141a46603ea086c11d1f2203ec08481b101560b44186837b155606a408691d10dc205a46f08127028e3662086c30d01f60dec555821910b62882084c11d01f60dec55580ab1f2218940a0810d0a360804167830d058a07f400f8249120206c410682c10302042450a42c182122a62106ca370302271a100c0fb028204741bd8aab01561a147c8912f092a3f643f386f313b21ec433390d515b104367c8837b01f62aac08e8141021a44bc0558685070e0c9c2d58301040228dc568853306ee2fec28a87e50fd21bd424a8607082a11643c28749089a02ec23f83c7049a14d484e420183521c22086c141061a086408e810d030216ac312837b01f62aac7c882010bfa083406b91b71d89080618680ab059e03ec1bd8aab1f223fe48a290d5040109560fe801f0492) (ReplayFast.packedGroup 6 0x7921fcc0d5061e01a4360805087eb215402843f3832e01421ebc3d709b50fc61eb847c87db0f5c23d43ad87ae0eb21e7c3d7079d0f261eb83c887970f5c1e543eb87ae11d20e4c3f503910fa61f981c887cf11ac0e443e588aa07221f0c47303910f761f881c887b70fec0e443c387d207221e0c3e703910eee1f281c8876f0f840e443b587ba07221d9c3db03910e961fc81c8873f0c2c30e436186d60d82080c101105d0e6e012856285470c2c151434381d20d0a1ccc6390a910e569378006872310b44bf427f800e09fa1c6c57907850dc67e1800686d314b4630435383920ffc82583ea869710fc233433f87da0722092c1b9001e0492160c4d103910ae60c28978854306144b4427b830a25da12bc18314e109365f9805084433f541ab811f061e06ee196887c80c31ccc39e80eb00d2197c1a580bf00c103ae37586e70c4a0b02030c0610a5e1772030c7d30e7a1ccc178825b06e21a2c4fd86d503e61f9c3a282b9037603ac3f88fc903e61f1c3de873d0e660bc434581b30b9e189435880070dd601441ad80690cbe07d43d6837b049a093c0308603067e088497686570e86072491f865b0cce4d0c3b740eb8e7a1a2c1b882f104b61b543f38745057206ec3e3873504f6095c0d985cf0cce189441680070ede1bac0e48051099a1d0c2ee80eb0f0a0dec9d1427b8d161adc331834f0dce095c26e827b0d790a161aa851703021cf4399900504f702fc3e9413186aa3edc28b8ff10509035e2d5813080bf035c02f426f81aa0a84137819704f509be06a82a1061e204c206826f0f46067219cc645094e074e856833903a50d4685090d2867342b4315862d1d9d0cce0058c7e864b425c0c9831d830224ca18cc17318fe08620fec16b03f905360a6815d029e32320a6cdf5029a337a17fc07f1e4603c217ec5a903910bbe03f8c8285db101c2de42eb98860c62173c8a50475048e003812321a50b860c0804c801f005400780d285bb2014003423b8476104c0e442db88d2072216bc42525990b4e00382a0858f048c28e82a08337066c3d442c59f7a11da0a0c6e102810b0635b81b285770c1c18282f713c906b620881ac8567224468e84211a3d0a86028827f05261adc0d988af06e216ac09881910bbd0a4e13f8f91072109fe028948f02020c3c1378b5b065108be028822f291e0c3c1374267874a072212ac4d31f29029e241811f224501ae0eb81a704ce060c034865f06ae0ba41378351013a029c2e7851705ee215412a8f8300d5029e36e81091086029a137d3630a45099e03486c084c313640e4425786e221ba11cc37f017908862ea846f0c65087e24b894284371bbc6a489368403027c04e8acc83fb31ec10c4103a31a516a032c2cd00ca040c87d41cd8aba1302081c10321ce4d7c2d281ad87d60722081c2cd00ca059410f90490206242427984f50a6a4be482990d72052409c8b58c9d06260c5400380150a9a0dec1ab92c3067e46b4120941f28320ebc73c4103859a01940b2810302850686079948e8337066c3d581810f59066e0ca8fc90fa63e4c0cd878906f20c343bf832504ce1eb20cdd1e50bd906562f581850f59040606a881300d2246a05cc359273243bc2ba81fc80d301a40288101109e09fc1ac834d030602e408486dd0efe173c42a8187817e0c7205cc06900a2060c080884f069a0c042d580b90a4607ec43885f510aa103412d846f200e027c42885cf0ede0a4c2e580bf1f5902e603480510b5618940c18101109e0c04117818710aa0c3405c418b8cc6173a05cc0cf017222846b58d6f1ad9061e117806900a206f405c832908ca182c489410180d23f84028946f0a46215405c88990651029e1ba86090da61fa439787c10472037c7e6406b8306173c7db91f90cb651c43b7406980d23f540358071014e14ac8b6807e814f01ac03880691faa0cb41878359014e029411082a0814f09fc0c3863f0b9601a47ea832f06b251bc31281b31fc20d8c196830f044a03c40808107053e029c3f2818b0151029e28b80a6831715045fd41018176145c152865b0d721f4c38c8f93015214cc0bf812d02d902a62ee920f0f5901ae003827f0dc601a41878fe100d60404658406b80d23f54187827f0c7e14ac36380f280d351bc13f835900d23f5c843832f00d602a40c38195233e32c20c3c0070dc609fa080c0f501e6029492940a9800e09fc37180691fae0cbc1ac822700d6421ca37827f0c7e03cc3948cb080d701a47eb832f06b2421ca37800704fe01c403b807d039a066c05684cf00d6089c05481950f7502a63eb87ba80d721cc9cf81b704c242dc084879b031501a6003827f0dc609fc1c1946f06b201a40fd8195020201ac1128227015217a46349035030e104412b418784fe0e0c03481fb06b2040403582250152089c31d85cb004e141c5f0410183f651bc100406b805201a413f838328de01ac565802903f60d648f58417003e153419f81ad036d01ae03481fb04fe0e0c1ac8b9300d6032419f810108c101a603480a904c201a405280a928de18940d983210a2e09fc003838306b2068403885b902ce0594267807d0a16061c31f881c830f207410d87cb04de07240c384b910160ff475983f91031068603480a501e62604a3780990c4a06cc28b800706aa05ac083817b0e1a1c5c7c987df0d7a202c0d0850b00c6))))) (q (q (q (ReplayFast.packedGroup 6 0x13520f6c37f153a2a7c28b836b0ede00a452b853505f6226c40685d1151500a61bf817706ba07b452281fb117a04bc2a98f490052149c1778225002a02b422b8193178a0a8c4d741ed953e145c0f681f9832626ba0f6c35d04ca0c2c36681030d9a2a7c1a4836b06fe07b43448a8b060a203413b8e7e83db2a7c3b78a9d03da2a2c44d84f1087107b616d90a483b7001c2e741cb860a209a0e0c359236505963c183ea8013002400081c124660c3c0b38165061a05140e5880503b6027c08686011ef616fc48a8ebf1b5a3a742578ec88397070403e807b00020594004830d0c4a072c0f685450b7e1b7c422809f05d61a442af8ff70bee074a0f6c1651ef600220e5d11903f107060b281ca8357477c044c4e711e2473c5e14001845e01ec0f681ab001205940b382370002424405a93b3011a02240e081db8a32027c5c341c1832e060c0d381c1108229ea0e0c177032e060c0b2845b21a647f427384eb11e2297c5e1912b2166101410e8cbc811308bc004816502ce027c8b382e9001207b40d58001016a07044998347011205dc0ed830b047902260448932847b24cc4988365041f143c4a041db83da05dc00481c100020264497818910821c5c3ef88ea838307b40048165038205dc8698f7b0a3a1a1408541c1a1aa0022000c22f00120594000809f880607e2000c1ed0012059c000916702ed0006000818303da002404f830b05421a2c420810b8a660ddc0c2897308a5027e00081ed047a06ac11b822f00120c440c2818312ba199c089848d02ce14d404f80a3084e251442081c0813f06140c1895d02260d34299851519de05ec247871709c609ea000c23d091a06ac0f682370a2a00240b382e9013e24cc1a38001021624bc0ed8cef02f612743888cf30e720a241d080890c01076e0f68933068e06ac11b822f0012059c213821b125e24cc24682e90622199c29a8089038318041078dd71bb62a9c372410b800207b404f8933068e06ac11b8515045e01d4004816502ce0ba418589310216086c499848d011223ac3e98f9323ca24e2044c5b50112129a085c93112660d1c2468cef19d205ec24e87110e2e1bcc3ef85350b4623ac8658ced094e0ad491f400183da027c3f781ab046e0e9c085811302f2127c497830b000224c204fc1ab03da08dc1d38197013e20dc0e0810b0226127c527830b14be0006185816519ee08bc03a814522da168c27780011a0507060f68167035608dc04f822f00ea00240b282e919de1274679838f0a6a33ac0e0830b0b4633b40ed8cf1080a157426141c18a6a065c2468a4f0c022144865831b14f2035c0d3408991da24e2000c0890382000211ec23d02f2343211ec1671b4108be0f681ab02ce08bc02e8081006a00bc11b823d03da08bc02e8081001214642418bf8847b05dc133823d109236fa11ec179109234b20bbc177057224ea0bbc18302ed08de00b819704ad08be0b2800903f315745e141f1830606146fd41ef83de07c479b83b31ec107c61db91e91e7d07be7ac8f2d067e3d420f6c16500fa072e00481c58a6a157455a8f7a837f3c8c2b441ab908a00220d3c19714e505de0cb8a7481f33a6475183b31d71025e74b83c11d250026004830d012e01f4a47409780120c34a47807f800e0354004830d061605940b382e90dce22cc03f83910d261cc43318fc90a660ddc3e987d91f261bcc36a86af0d0a08f447881770906126425b407f9166001c03f8ecd0f0203e203fc8b1109206143b74009838a0144004830f00d2455c003807100fa05940b385a3012e069c03f8499035640dc32941ab893242ec61384c6834f180440585ac812f001c3c080f910160e3404b8e9c81f312e424191231821025e003860110163afc19f83b308823d4203fc483096e13945ec4009862245b40e2805100fa22cc0e28051000e025c03e8009083221b2004c1c500a201dc0388007012e0d7417f8c4900fe08ac03e80f9001216f443f40098b9618940d9851705d2002207cc1c500a201c404b800700ee01f40b2816707220d54188835d0b4603e40d3873103f22fec3f287d523f645f43a785cb090a01fc7e841a7834e01f445980430ef60ba4036882103da479c38f40f986ba001c1778485284208f44118bc6812f071402880f9000e0594174831103560dac0df865f0b9e0d1428783810ede1d5424287d50b72499404b8742837f06140d5c311038a014407c800700e201dc0b28391177a168c0d580c718ca072a0d5c77b0e620dbc12880430c0614c436b87e50faa4cac932874f0de2121423140f9838a014403e82e900da44cc07c877b177a17ac41088b303de1c7c396836d046e02ec30180070dce243207cc165038a014403e807106220ba4036836b037e06ac07c41bf800e1ecc3d4850f0a2e1d3440684850b96176c1b385fe8357001c0de836b25be1bb431281b306920e043ab8723116607ba07cc273000e1fe43bc866b0f120d2428781f511660e043f987590ea61d543ab877d090a404c3ea8723051a06ac7db917d03e207bc32e820b0b9a06fc3a380f919e9071603680d507e60fd414783fb045e44cc2f5882104fe09d48ab81c484ff09fc37392de845f035411783fc814309fc05043fd851e0c421fdc20902010fe60348fc90d9d0a3e187806922ae03541fc828f005e42fc8a9428f80d2455c67c80e5051e) (ReplayFast.packedGroup 6 0x3244705815d004501260298c911c16011c024804b1bba37e470380eb1c06439c706869900a903ae0298c910096381c0238ddd1c161a7402a402380a6324470580eb1c1a03fc70a869d0d2a380c709814b004603bc7028401075e382470390dd0eda1c0c11740ef8046107c0758e0d1c1603fc70a86951c2615dc0298c910746009470480ef01aa01bc37f878307e2189417340ef8296014402980e71921008e0a5805319220864704823d01d638340298c910046381c2008e051c1203bc6ee80250296382c07f8e150d2a384c34e8e0301aa001c03787010f260f5c146848d244236320a5c0eb1c1a03fc0a58e0708023814704816504323dec077c0531922009470580ff1c2a1a7470181631b1a127c077416581d6383420085970a36385c5d984e9086d052e0298c910046233207fc0eb1c1a16540298c911c16303c5fb814b1c061a8c0ee8e131c2e37e42bb864d221e00840b28401222e2f6c07f82d905aa0cec36d907f224e21dc14e916682cb03ac7068e0b0296380c70b86a31c26443c70491111c220c140298c911c0e07040118257088a1b844f8414b9c2e014c648814b1c0e008c10c841f01d638340e08579221a3824312863d045a38443b4844502c90706029840a829703ac70680531922382c2008e050296384c2b8849d0ec61e4c1eb414b81d63834200910f01fe052c9378cbe8297443c28c8b8724de0a6c43b40ff81d638342bb80531922100470280251c12382c0fc848d01df0f5c3ca870304ed03ae0298e0b0b4e1a9434c8e031c2a03ac2d380530359015625f8e1480a7014c705821d00aa073407784071c1a382c34f86991c2643d470a405580a6382c0af8e0280a7073407784071c1a382c13a80531bba073407784031c0e101c7068e091c16002403282191bf2107c02a81c10d3e384c34c8e1505a24252029c1cd01de100c70384071c1a162c01a8e091c16014c625869f1c2e1dac709879307ae1a9434c848d1c063854874944f21ea383c20f8d8d0c5a0f8c249849b088503be70581cd03da1014706869f1c26385c34c8e150d4a380c70284bf1bba052c6c6829b0992002402e8c0f052a03bc88a82dd07060c4c85e80ab0a9e053c9c282191ef203fa0a5c14b095d07b67028e09039a382c703840905420a3c708844507921d9c80b81ed1c261a542b68e151c2e206c70741ed9c0e073420482a11c120a3c708844507921dac3c987690f0638142bb82b51c0600240f686250c52411470b8e0f0ab2155c36185f726f612ac33c41ed9c1207341f583ed084607b43da42b58aee0734705815f0d3a0f5c70a8e17091a193488786790db607e2147ce07039a10241508e051c12382c8778e0f051e384c35186950ada380c70a875d225641846fc8055079d0a3e0e6828f08110a86705858f0b1a164470a8e111bf244ac70186a31c260a3e8888e16851b127c0a583d68513116413fc27b127108760ab8d8c839b382c0e68e07076e38220e6c3d51c16165c2d08e0d0d323852075d01524e9008e70583c3039a012c0a28e09043a40ac6fc81dd0b22380c1e780eb0eda3634381802304ef039c037421d80da05c40b580eb839a08747028e0b007e43d470980eb0d3e38342bc835084eb1a9470140eb839a0874702804b00da05140758e0304af385c1e38e0b1c1206b42bc822d0ed61e4c1eb86a3091a07e4709422d879e0f2c2c68591088e38446fc8d510c7a08b2075ce17039a0874702804b028a095c709827504ee001c405830b061e03aa13bc05101ce382213ace0b091a0ec41eb878f20c20f3c2c5858d0b2238347088df90c7a303212bce0b0b0607e424683d70f1e41841e7858b0b1a38348888e1083f319340fc873e839b012c0a28e0b1c2a43743b5876d0d3a1a543c987031c06384c1eb848d1c120734117c22f047b039c028422f81aa001c037860100460a6c6c641cd878e14d40e6421d878e01b457c41f985a619fa0f6c3ab19f107068a88e11088a0f8a097c12f08d906a60c28a2c81af09941ae935303f604bc8b9837d00320892026c61506d101160148177008a26bc0148191127501163b7804524662a72022c76f0c4a16ac0268a3101ae4acc52b81a90d762a7c28e804514064e444a38b5f274e299c8a0868b1c71035e2d5802912761dbc36f8a9f0ba60c242328a92809b16ac014893b0c4a1dbc02686df038229141ba80d7152507067f083f70c0202e4764404da4d607041178a448053087454e81f914ae07b451880290d762a7a014c21d005229d41b880d1009a1dbc36f8eda83db1dbc091821d03da29d41068a45153a18240fc83f70c0216ac7648d6f1dad07e610e8a9d0ede08f453a81f9153e0dc436f8a45071208ba0fcc23d14ea07e4518821d153a220c52280ab14ce1e64549423d843a2a740fc8a31060a0d8454941f9843a1dbc09181f9148a08340f68a7483f308f40fc8a74847b087454e8f91045f2484533421d8ede07e49198a7483f30dfc0bb8029824600a2076c8b30d5900a61bf817706d61dbc014821d108a2a2a014c1f901da291454f851706920dac3fb830514ae419c0148753203e299c97a868b0012200444040ed953e145c1b58193135e1fdc1828a57101a0d74076421d953e145c51885db060a20320f6ca9f153a07b4518821d1f7d07b654e8a9f069207b453382f311da2a4a10ec7d31f26)) (q (ReplayFast.packedGroup 6 0x12603382d880271f245f381a8800f1ba4116400180d6151403580490112001c09e800917ba022403580010026120c15b9267098e047c27284b3040e427c4598f1a80270224a47806b0112004c8b68265027a0024000807100ee054412b81070b3e067c191835d00823c8c2f980f1013220ac5f289670a2e49947f88b94833f0994151824480270024103801282a300246ab82a704ae0d748d7942b0c9501260248ec281134fdc035c13d011201ac0b8830d047a434c0a8414b87b60edc19f8cc281b33bdc1c68ee080d704f404484c70296067c004806b00e202ac8a690f680d7002403480511f96330414980d922ae01ac011419f829605463738007800e523a0a5c13d038903164b183f70cc223f2044c13d011200245ee4089827a40b404482e3061a09c44788f7b02d6052c11d85970189052e00086e70dd64ca430f40898d1e40dc09e8089018b0aac0b8830d0341022609e90d321aa05ac044940a80cf0f6c19f8cca8003000429a867d000214d403386010a3a14fa033c0c5000300040338007027a1b9c8c980ab061a43dc0b8849903a1019e1498067027a523c186877f21ee0d6c13e902d0355019e0008601231e2d7c361948f0dba0424310861903a500060a58151061a523c0a8830d00020c2c0a580070f021264125864904362bec47b81ad1f7a1544136837d205a019a0a8c14b04ae05440a5819f000e18041329419027a07e446a82e304fa07448168103058e07920fcc1f9197e15f4325419f849a523c1bc8aef0ffa18020a8c14b027a054481684c724ce1a3434784e504de06ac0cf835b291d09be09e926709ca131c347868d09064fdc137811f0cee095c44784b50042427c47b426f800e42ec9bd8207068905460a58257029604f447d82e30d1a1a3c0a8926709ca067c10d82651b0209163438afa84374dec25d864a83571a3442390bb26f6025a0cfc0072032067c1264151827a09da0a5d22f02960c2c58b8600829743f409e81aa818b09bc869409b8216086a018c011009e0d5450087d31f261744312851500a2026c20d837b12722fec94b81810d0a25b410c8535061a0a1c09e82b702e200c4823409b8ac224e2027c35514021f6c3e087730fa6406c7c985d10a2a10547d084590c0e14bc1228151241e262c900862f089a026c1da804f018a1c141e74011926e14cc1b0898d06ce25ac8f187e50faa3edc8fc865b130e0d3c4b0801112ea24dc0c08219061e047c0a584b886cf0d3c4b080111f2225d21b0c01106c225d21a7c937069e06144ba434f869e08640c08936869f01441a790d5130d0d3e028836712d6251c4c6834f061a47ec3e98f9306f212341398937027a0adc0b88bfb00621a142c04367926e0d8494c898c86cb1d4494b4361900a014213dc02319ce389c0f391631a29030e13d80c3030a132a1a6c65f01461d0a195c37706550d1e1c087550faa49943a143459e363bc41da8efa81db0604403873d0bba479434587e70de603b219ec37706d61cc2195c41506550cce02186130bd50c7618e833f07d23ab218ece95074a3a6203fc07d00fd0c6e330804486133044a148ca282970c6c184831d096200fc1e285791f22052a18ec2a716ee0c6218dd1950613435402842ff8cc2250206ccd0b1d0603646ad415b82b63a140ae8ca682b7056c0af8cae85f70f841f385e485eb4a1426f42d985b23cda0f2c1e51e71017e0c0805e85e7198c43042e9909201120e4c1c91e6233141e18f2683930ba40e483df1e990ba666783b319a90b7640b8eda85b333640e48f60835306a455e42d789a60a3216ac18522fa10b2163c2c723d20eec66642c799a60f74797417b82f60614288804485731b0c8e042b58a6a445c4848bc2856712fc1ce41c38386049c47a8db885430bd4949428f91220b5c159411d823a054c0a38c8a823b04746c4426f84de146c044821903260a3c137851b011208647c8909706390a6e9558b94851f09bc28c851b052209bc28d808904320984137851b011208647c8889f24c60f9428c828e852b165c7dc4291a32e308c07a428f913e3cc4133828d830200a213ac0e90665012e0258e971d560f74657408984de04f4185808902e1086e05a821b1a1634543528d128217042c0bb426f84de04f4185827504ef2f740b8427584de04f427284e7098508f627284e7047909be13782c7266509be1c487b684af16f4125c33d1d9908f684d84c0826b001c37c917d23f249942e5874f0de204d41b3422f800e0142111c647044603d2116c5fd10123b5210ec069044103b613080ec83eb05140fa81db123507d635b873d028a18943db82850dc60d5c8f689210f5907b60c085de83cb336c1ef8f5483bb17bc3708470839b02740e0c1f50f4103e669783b31a71025e07c8097076a0fa475041a781aa523c02881a700d209bc05a81e51a22073468d91cb03ba01a402881e5016a1fd40e041dd8bb2116c36441cd80d2079468986a31a16002482f41c1820201420d3c21903220142026c24b0099066e0cd8d731aee0ed46be419b833635c41f48d7883370ecc1e08d7482cb002401792c4829716fc1ce40ff83060fda077d419073903ae0c181a680ab34a469e86a51a85014e0cd82908093012465c404b80960f6c0e48e94809732a419f8cac80930f6c75b40239c16014c648802307b63822011c04900a6) (ReplayFast.packedGroup 6 0x3f243e98f930226010c0308051045e4a5c3be875901460a0c2f98052817f189401281b30086018411786c90f0e4a5c3f287d51f6e196c2e3880a8167082431281b30a2e018402880b30f0e4a5c3f2870f0faa2e548be820b0362008a059c6631f921c9c3ec40a3890e04dc8918c970ca1010e20f8025009a010c3e98f93014601a410c818100ae1cf2051c0430fba1bdc3e98f930c4a00940d9851706aa01340518b95020e031c059873d017e1cca059c625004a06cc28b80430fba1bdc3e98f9301462e5408380c70fb21ce41aa8377252e1e1c335866306060c7c05983728147107c1a680a3252e19aa063c025009a0d5c02187dd0dee1f6c3b987d90de61f4c7c9841f0c4a06cc06380d704320c3c0dd8fd481af060439e831b03aa0112063c41f0c4a06cc28b804d0442086460b81810146176c39e8b9523c60be40ab84e1123a08442174043883e0094026862503663f247db91f924ca196c0218c17058618d41ab830f24a102a67c98057a3ca1772021c06100a2189401281b31f9201340348219117e060402180a51f6e0c6c8be85cb01c6149c02b80f30e7a1a2c17c804d00d2018402885dd01da479400d87e702ea12143a28543025a1f8c3d6405780c2014404c8181004a1cf434582f90c4a06cc28b804d0bba47943f287e70e1e1d145ca81470fc61eb41bd92c31e45010e312802503660184028804d22fa172c1ac80f101ea45cc11580571cb100960128f91008501be186806100de0142021c04300c208bc0128051015602a42e78047808e3f22054c04300c208bc01280510156014c054830d00dd02a6030822f03da483c3f281810faa3f24338406f89fe0002021c061045e009402880ab00a601bc36787330362008c1588248804b1edc0378025177a010c0548061045e0e4428b873100a2031c04c80f30176032409a87d30fba1c6437b8875172a04b43cb40a980c202a402840c780c2014407a80a980fa0002021c0250bd601bc5de87310562010a037c0a900de1d92054c06f00c2014405483210156031c06b87430e66011c9ec40d780c2014419087a6818f01840288321043208bc09f40bd80c208bc45f8181031502a603780250e1600940c0873080df00940308051045e51bc1c887310dce01bc3498fc90fa63e4c0008b7b00fa0f643018333018e191c111845680df0184028946f00861cc418584190de201bc2f5832b09fe0f92037c35d0a3e035c151888d027203a40ac4025804a02f2023cfdf015100961bf8061045e1b9c02880250c96013402380f5000204f413c830b057e0e5a023c37f00c208bc373805100fa22cc766402586fe02841a48061045e1b9c026836b0c4a3adc08885b3025e11041e9840119723b0c74f839b004a1fec1c0880d0ea61d5426e8f930faa1b5434a9064804b01840288cb91d6e18941cd8ed5004a0ab41178145027a37a4023806f0dfa1bec37f8701202e1c1c3c187930ae204cc1f883d71dba03dc20f848d08c241ca097c06100a20dfc11786e7009a02f409e84c700fa05ac1ec8279189a4614985411186fe013400087b6809b044402680a1067a1774297873d06920a82088c18500990406030822f110903ee8b085670475037603e88b7018346941ec404d8142145c1aa80430ef61edc8f2933b0fca1a4c3ea91fb0d7a1d3c32d8483023e448c02640bd830a064c3f840a180c208bc2e780a100a10136030822f00a201340ed80a1830a10b2026c967067a013408492490fa63e4c28481851f42010a026c0a10f6e02f403080510a2608bc373877b00861cc420a852f23ca1f943ea874905aa3edc8fc847f0b96196c3a7864b0c8e047c25c84b7035e30442c984ed01ea03cc0b580a5009a260205ec06100a2072c1098715032a45b409740a183ee0cf45f292650fa63e4c0e580fb030a0d1a04ece4503b232a2043c03510d501860438329105e417c06a854700d25134847809d0202060c5ad806101b9027641785471f220c3442783010a51021e41780a10306069c96881010b9e027428b80871f22213c33194590fb21f6c39c872b0ac9021e0c1882f0202027405081a725a2173c194854700d21cf40438d1106863574060819f2676213a043c1830e7a20bc2a380df0012021c0888061833e0182050c1910142060c3f840a1817a02841bc839281432fcc050827303060182050c23903220354427819d01421c2a0cec547109e01a40c1819f033a04240e6865e833f0c3c9b187ac833b213c169819c832f05746f6416f8afe328a044c48b1785010629a8001027a16cc621863f0c7a0104263821705c613145ed8489067623ba020c63d0c7e000409e8c430b661b6c3468cbf004208140448bc309ee122c2e4901d09de0cd41978327040605bc131940b008102262208170807b04f400086db007a0d7c171868f0d1a02240da864482a3065c107409ba466042a044c645242a1eea01ec13d05c61a3c1988077000248cc3668089007a2e041b186030d0a188c2a7873f019e35a478280df0da6030c48587e4811314d424185190b8a188a01ec077000248cc01e86cd027a0b8c347868511f6188c6358845013500f603b8001027a022401e83368113458409e800105d649346168505036d01de03b808902a21b9409e81711ef64b9487b4151861a1b92044c6e300ef1514038c0d105b9019e16d82fb094d))) (q (q (ReplayFast.packedGroup 6 0x65e77a8efd23d23b920cac2911d423aac8f48e968317062c7988f2916f23cea0c5c18b1e9a0ed47ae418ba3d20fbc7ab4069822601f403483b7076604241488e94830f2f0469840079f02001a020c041000d00f601e80068137026c003417f856a001a04fc09f000d05d6919800682d32f0c003415da27a001a0adc1dd000d05060a0800682b307140034153a276001a0a3c20d000d04fe93780068107020c00341399ef6001a09bc805000d04d61a8800682671574003413189d2001a097c879000d04b621c8006825720e400341218952001a089c7af000d04461198006821319f40034103a8ea001a080d0d3000d03de917800681db430c00340d78f8a001a05fd0a1000d02f629a80068167146400340af8db6001a054c6e1000d028e36f80068143151400340898a7e001a03fc53d000d01c628e800680d7146c0034069800e01a43d7807d0cfa14fc28e8071000e0cfc14885450d461a740f78f5300d64cd2038c2911d2501a600387af001201f4034867d1de60a44037c33f1dc101a600387af00fa0edc1d98007001201f433e82911dc5019e0918b2680c3001c47c808880a721140034051919a001a027c0070a32238a026cbcd000d011e86a8006806f001c01b90d520ad010e24e8176804b0bec0338010801f065c719400780860184003800f004a08bc9e04007809a013c00380470e65001e0218007004a04247c8818103e9003e007806100a2010c05580070302197c012810900c208bc2e7873d0f321772007c00700c208bc09f80250212003c2e98fbf0fb61f0402785ab114218c2027c181000d01360b48006801f08d4003c0250212018411780070ce21fc4021800f0d563f243e98f931f42177a021c0070f6d003e0078061045e0094443400f800e0094084837b06f21eac4908674800f0094030822f000e51cc003806100a201a4117804d01560dec00786690cbe40cc33586cf06aa0fe4331836f04b60bc43e992830e8e1c6408381f32062010c0968af32679003e003804d06f6018402880ab00d2003c0128109045e013c3c3867b04d63efc3ed87c10b560bdc3188ec51d0e180c0d18a8700fe03cc20b824124e9013e0038069001e009459b8108809b001c0268061045e014c034800f004a0424027866b0d9e06f42d582f31c9a3b2424c81ce809f0184117805300d200940848051001e02a403f80bf166e19ea026c06f000f0134003806101420094084800100e2259c027823080e301842278050800f009403080511062003c11780710002001c414812a80e30c2c012806100a220c40078025021201840288e911d9a0bf40f4807d1971003e0128061045e1b8c012800f0b3216dc8a081091daa3adc3148ff51db500568b180f2801f018402880a3002a21cc0388f91016601a4220857b004a08bc443837b0b7a41a43718073122a050c0078817121a360c7ad8f6d088e17b2038c025002a15ec02680b320d202ba00ac0b301460094030805100e200543db807d1fca02be9e38100802b028c0308051004a02cc03885bd00f20d6403982ef002a02ac7c880690c22018402880ad0432026411780bd030204c42e74071816600940268359015e47b403840b3814646bc0128061045e16f40598405080e035a071c3570551035e01186e3004a0184028822f1d3e395c76a8eb71d5220241d4843b01d20852063c5c3049d02fe012810900c2014487681c0815f0094030822f0dc502a60128061045e1c82053c023014e3d7a051c02502120184028822f01464c2c01180a901ea230405680b3015e0764727862904b23942057c0b3015e32ca059c02500c208bc9a040af80c200949858109045e18a412c8cb4815302bc012806100a2028c9858831004616f408488c1017e07647278629015239440598e44817f02bc012806100a220c42de8109196618a40548cb5195202ce5dd8c30815f0094030822f164e4502054c02500c208bc404842100d21e9c3a140a783ae078c64d40a380c208bc012857b0b6e01442de8057164e028c10c80a7236e45a440485251daa0c3c41840a382b6028c8c58caf02ae31f2053c0250af616dc030822f00a2015c593810900d220c44b380a70ba23b52053c0690141028e0ad815d02a6462c6d2405781ea02b48d5404380c201440b6807f02d5009631280250366013402180a300ae0604053877d04324a5c03487e504421f548fc8770814f015c0518025009a18940d980a7043a0184028818106aa19d42ef92970fca1c3c3ea8fb722fa196c2e5934501521eac11f8c17015a02bc33640a98906145c03080510242448c1c581071e46156c5ca40a780ae060431280250366029c3ad83650ce9029e012805706ee013405183570c4a06cc28b835500c2014411780691fc24acc1878fd522da1b341968463020602ec29980a723f21f4c3ee87190dee05fc09681eb020e2e5404c843b0f724cb48748fb9098d029e31a874d0eb208fc3074057804a028c02186250366145c1aa873d0e8602a47db917d0cb60c6c2e580570fca1c3c15e8fb70636196c05380ed0fe102a6012873d01521f4a051c625004a06cc1aa804d01461cf40c387328147189401281b3009a0a1405180b300d219ac9c086ce8167018402882190642305a051c625004a06cc02682850166041c05f80a3270219d2051c625004a06cc0598107017e) (ReplayFast.packedGroup 6 0x3d0c30080810076075c732403b801205b42fc842b25c900ce79d800900663b9a016cf3b00123b9c01684bf00671a747a2402d80123b9c0b69199036a3d0a015c133017a00ac0198441005a1302015c441017a04cc01a80090982130c7708e212056075c7314025817a022403880350266011c0048069004a01ec01584050982130c65f8161027a00b415392e901ae05dc0c68dc7093e3d62016cc2d0af602740ba910c80570024015803b01ae02f4098806f02a601a411b80bd00d20024023808900e200b40378043008100b601685850e7e3c1a021c00902c246640d7403b8056102403d80bd011201c427684eb00de0284023800900d200ec0b684bf00860e742c291790d0246b47cf8fba8087033c02180d10671010e6af80df1d5900ee015800923323ae474386a31d9100b67ae80431ecd00ae03d80bd011201c427684eb00de011c0048069007600ac15b8077025e21c404780550c0200b4782405585ea0a74215402d8262054c094860120f642344b18055002100ae037805b0076102405e813102a604cc0048069028a05fc01584bf169e027c03a849d07ae1e4480b83ad0ada00b471a4075826605fc03a409f81b2027c12e8dfd1bbe108415780110bca11945a340d99e263c5c21090951146179204fc1d704ba152c21090950bca18a473a402b826605fc037805b017a0224004814511e2058403a809f093e00aa04fcdb5013e364a015c02b075a1d8c3c983d700eb3c2471781d71ce1016e2b9856f1c6900ee204807b026201bc0a980470012035c01d805b1e0e02f4044807100d212fc99a81b10135016e0508009017a022403884eb027a0adc003803d25ca01d4782403b8142002406b840907a201ec05e808900e213ac098806f02a6011c01d81610272016c346803d25ca00842c4807581020e7c3004021804206943ba403d91f600f41cf880f0251016e0b0800901ae02f40448071008e4cd40d7403b817a01a401d80418842374c0208f6e804b0164098803500de054c05e800900d200040068ac12766016c220819d1b96009421080d7046d016e09980bd098244840c34059806a011c004805927ea017403a805b0002036408d819b1be23d5c0be82e881b3036409d83e903be398a09dc1df1ccd036677083e91de902c625781790d3634fa04fc1d71b3d020614e86c4806b011c01a80810b0e04d2040c0bd00d202c41c680811c5638a40898b770d3e38b2040c0bd00d202c41d1800901023bd406c811316ee1a7c77c4081871a02f403480b1006a04ec04f808100b6054204fc13b071a02f403480b1013e04cc09e890902a3075c734413b8d4a02f403480b1071a3d5c0898b770d423d62058c03500ba100c04040138452004a047c0b1016a023c0a9411b898e165405e813a801b00140068080822b04541d983e91b8904566e083c11b79033677f83e91df9030e0c583c107d23c9a04ec0bd004604ba020c49f02ed00ee0b78010804702840808071017a012c089803b080a10041e9916d008e01bc31e8017022a007496a8319222e010401c80c301aa18944608023013a03342108e4f03b232ca066c3f10ec22e12061c0cd018605bc46040c384a223945e58177018605444994041822a03d472e905f0532067c71d4017814218f402585b3017a044c01d84050802165c03780c1040a0084020830b0346445c0b584bf102a0a640cb905f002e23040d08022808300ec2cb804b0b6601bc050863d040a0084202804702e605c402084bf222e205414f80a6809700ec2cb85bb007602f4025800900ba4d740348ac0809715e4025403b8376011c05e81330202130c260807100d632fc08d838d232a06f4043803b1212417c0cf8868823702f409984c1037616fc02380bd026613040808071197e165408d81bb0d2219542dd840b00120a9c152835d2359046e0dd80bd023604cc26184c102c216540de840b223d06f62bc8134837704f40d9c13302d101fe4558bc500e201fa027c483017a013c4848c8e8353180447a804985b2012467083dd1e7d069e1008667043d059e621935e80df0284080807100d606a4080804700de069c050823b02ce058409c90e9036606ba0dac6a30d423cea02ac05508463d0c79f86a51dd906ce09980bd00de058426181390b42059c080806b00e2035c2fe912f00ee16fc8de8690835f02f411d8069020201ac0d781b182de3c120d7c0bd047601a404dc10100d6004409c868500e2011c13f8f0508b2129c04d88eb12661f4c297936a835705bc2538289002105be11b845b01d501be080806b00e202840d4806f0142011c0d5800921d23b02037c1ab001205b4080806b008e05bc03880a103520acc204806f03161a8c0f741ab820201ac023816b02e601940d5919524ea06ac02381010afe01aca1180a1026602f4200863f221a13020d5c0a1020201ac038823b035318fc5938bb2834f00fc21841a3861604cc0bf8163017a130c1e98115052e046c1878047020201c49108167027224b408985bf026a08ec5d980c110d2065c82f819e8343389c211809c833f07c417f8176832f02d40468f8e81df21240bb406f80de065a03ec0bd00d101be03e83b700dd01f677183b31de501a603e8069033e0224038810900123ee42d080ee833f1104034419d9ede3d0419f8f64832b0c7475c406980d2044c03e81090329)) (q (ReplayFast.packedGroup 6 0x25a004c04700a6002400b817302e200bc25f8033047600fca27839c8067005c004817302e204f409980bd02ea027407d8909014d00be0d6840b007e06f200bc133001202840298047027e01bc05e817500f6001c03e83c702d2130409e902b116e1a1499a85bf0076005c65181b70b4e18f40178237051e0bdc1808305160d00be26780b5011a094411388e50682010c01981770a5e112c36a87e50fce1f5437991fb0d520d2c0eb8d52805b0f1c0034009827e011c004802d02d6488405081a3026602f426183d300a605d4021802f006608dc020845b19b2038406d8d37211e35ea017c175027e011c050802d001205ac0d18043005e03d2021c05d11e9010609c8685008e04fc0ba80330a5e042c499948111d500be0508009005a05ac0d1810702721a14080850300a6011c09f8175013246749e2802f008a01042168a4f25560622020c04500820d5496c87dd0dee05ea020ca9914ba06242978fdc805f140c0c2829b085900b60298047001204f4017823b232a019409f8175005a2364a2780dd0292097c0b7819e805b002407a8053008e04f4017823b232a06b425f806500de05d401688ad046d00b60298047027204f4032802f008608ec8ca802d18e634140ec8cfc805f05d404e8310805b0124020802d0d32350463880af0c020a64017402d809201042d381ad1a9e02bc300830b222e00b2024c69b0d4a34fa021cd23001206b40218d3d18ea350c34c8d4b0096445c024404b801231d4167804983c2341a021c0431a4600240d68d390d2a351c6a280af1a6a002463980f501ce258c25f81a302d5010e34f8d12805f079c67d402d9a1231dc0f08d44802302840d580a3005a00442f2846503062a22016c1ab005e010c01684a6808711bc0188990805f116422d84a6804b007c07980250af6028422080a9221a04cc0264025803e03cc07880ad014a00bc0918359004a002405080a90b7a010c00d8227066a012401b80f3088206ca024c13318220574024936501c50126004844100c20c4a021c5750152010a012c35901ae0e1c5f785750085007e024801f019e009404580e901a6018c0ba91048093007c06780250372022c4c080e901a6018c02480ad0a9a164c025806b03fa0b9c1e2811f00a20b840a6406b8152191a025c0ad00d5012605683590092012c5dc806b82ea019a025c049065e04ac0b385bc809302b4024832f02564412024c04902460d645dc857502ea17da024c35903fe2ee42f09140803f00941ac814706f6007c0fd9369009243bc9cc404983f60dec9b190ef1b3500961ac8025028e07ec9d28225051630b2012c359019e184462880f501260244115802502ea010e03385b6804b056c176812c8047225c02840138046004c05e80470049008e00980f5020202cc03591968027004c01180430475008e0118eaa808701f403a4013802616f2011c19507de3a5a009c0230262028431f8153009208641308013052a010a024c0a101520e5403e8059008e01dc0258049035201760c283f680470404050823b012e017403580230589004e0988153014202a409981450882020400991d701e102060a2802f05ca05a203bc13f008e32fc2bb80bd0cf2193c872407584c2014202dc4a30cc20a32015c89f112e1744251402380ea008c05480a3164e16f401583d5047500ae01180a90b7a016a011c02b0b7a01bc0118075010a08ea02dc075012d00ae01180750c7e00ac04b83c7000e0212011c075004600ac03e8219008e0a34931889f07ca016a011c07500ce008c7dc809680eb40f42bf8247121e01d4015807701460e1458d85fc80ef243c0159423016603b409982b8805718fc0154075a37e243c18c406982aa3722015c23b008e508a011c63f0b79003604b8059017a02240848071005602a4011800c80b7099c1608f3080b307240a580438392010c66391e919a101561928bb0808707241dd83dd1e51010669086991a5500f60ba803500f6001c1e380bd0266130c09e803b817a02240998409017e16fc2604035800e0f1c05e81330986130409e92e88057001c05e8069005605640b083c70b7a059445980f902f204546e6403381d609fa015c053184500960898c22801b08dc0bb82670c0203bc0c68f3e800f02f40348145001200d402c806f0262054c01285a70056001c00683ef15820fa49d980c3019a05b46e484bf0161001e00385a7081202f4044807109d6028402380091e0e3c1425f86010e7e05b42c2808100762d3a003c5a708120f4403d80a1017a022403884ed09d604c403781530266011c0048069028a16ac02080d700860044210819f00664ecc0468055027a0adc003809b233202043e8803c80ab05fc02a8f0b1eee1a6c88d8ed280ab169c25786a51b6e3c7c8cc825c808702f4034816e808302f403484a70bca116c016c183152d00ae0128059006a00ac00480410b4e10241e8807b017a0024034804301be039402a802d211e1a946b940559a3a423c6b340438b4e02f4044807109da13ac098806f02a60284023800900d20044021828f1dca3ba4047862d094e035c0cf86991dda3bbc39f8601223612fc2c2919b007a0ada021c6a51d2d010677186a51e6100ce5f386a5051d00b63528d2c805722cc012c035004a00ac795802d1c46002477380bd011201c427580a1008e00cc25f816d036a) (q (ReplayFast.packedGroup 6 0x14028802b00120014005800701a2014c041400b8016001e004800500a614e40068007081e3aba005c00901a202ac7fb8fed028e001409980bd00a600b42624009801203cc07a808b0016034c007805328a5003e00480f5015a011c00480f301ea022c00580d300c606e448180128017006400b837d002a002407a8005014204c40058011049e003c0e3801d0ad60b248d587ff0036460400f805100a6003200fc0130b661a34010401b80120064002801b00a1004600c801706fa00240798005066a090408282df003612fc10c801f0359003e00c8015001200147d1800f00a1002e0508019002e0df400480f30016041412780110b322eca00cc015000a0c5c0508019002a002407980c901ea022c011801d004e005400480f3019203d404580190142005c011801d026204cc009800502a602f4080804703fa04bc26284ed22123e342d981988047004c011823b1f562eca011c281086900660028051002a002407a8017059a002c00e8131000a0b449e38013003216c42d98021062e46ac13482d728610076002864503a6008a00cc0150241003e00d800e802f006400a800901e603240029163062a0aec002801f043203d40538039185a048c07980f5011600e400e8c7f00360a7c08c805b002d007e02b80a68033002400c80110c89006600a800901ea004c002805100a60404023823b11b214e400684311d5d00560048147002a03cc07a808b0026014c46c80b6802b051c0558047014200240798015003e001405480510146002407a801900a6017c7c6811c8033001400c40158156005200cc053005900260098019080a04cc0048595009900260098019080e0024017904502220014028802502620284051934102a600cc0788083024a00a2019c0130032101c004802f208a04440028051004a04c405080a32682054c03c80e9016e3e3404691eb00530b84014402f8012006401f80050012004c00c8405000e04c420381530a7100260098019026204cc202840701420014019863f015e02a400481530a6208641838377008e0134146805b0d0a095200cc013006a00140298101008e0f4410c8071006e00bc01e8f910032074c0c08a97154a01144338a6a80333e441ab8013014201c427680bd00f201cc00289f900fe1a44478818f028640a495294210706006201bc00500a60864015800500a6086401a8101006e14e444b81d3273e0f3401d8cbc806f00140238127020201c402982190596180402088b5006e374425f814f1b150106002821903a617f40a382e11dad00de45a8dd51ba21a646ec40358026028403c800500a6011c099840904320c240b4804d232a00dc01a902b0a7500fe8a0805300cd007e2ba8005014205041b8801f06f640040638c12802303d4009823b11b215fc09a400b81e603d40458981001602840298101008e0c64038843500ca08ec31f8399002217f201dc065225623c2014cdab02ae3af200dc0f304ea03d2003ceab000e053c0144007826600fc0b480070026006c66a8079005e00da00dc02902ae006a01bc13300260404026823d25d200ea00dc007003603cc07a800b1901006e0988013000a01e46d180fd006e006c07881bf008e049201fc0a10052001c01f804119763bf401780351b6101060508029000e010466a802f006a01a2020c15f005100fe6f5815f1be500d607e801300f2001497c90cd1f2200d201ec0a1005e00d609186e4805f00a4015c181001100a60028050800f01b40d68007004f15e40438134801b048c0154009872a02f40898175001210b428b8001134e29c401787d90fba1e2c37986f7008e00a433084d3021e4c6c2148b9510f6109c2118a5f013228a40138dc918a600340788243024900be0ba8009017a10b48fc810914e9002605e8193001100467cf8ff8800f102c02c40058006000409040038002001c2de8047000e000401a813700061b3469d80f300de0c3c1868c2904a64514974884b10d250c408686950be1000e0038001006a0044187830d000a000c616884b00a604dc01788690176007c8498963034e09ec63740058b32439c87d940b02d5000e000800700220c3c1868035026e000c00291b7274a00bc87385a2805f212c017914504a1001600180050002001c008830f109604dc05c80cb228a00f44b1841b1dad00f60008007061e212c01a813701fe0ee2017cbcb10d203141a540118002001c01a8171027a014c0b98011026600bc2cb85b702fe15ec5bf4007807e011c020803f000e0f1c01e80968083014c01e8c22807f010401f830f047645841868137017a0424099860102fe010c4b1825e808706b411d80530026030469d80f3010e0f4c05b814701a50106029803f061e04dc05e80d50082042482f86011b0a423c1dc40418cb6014c62c803f061a0c3c11d813700860e141c180ff008202f40818117095a058c04a84f8808703dc07f403f8476014c0b8813d02e612c401f839d0086047c0274043807e16fc1e2404189d60402019c0a101520004931402da8a6435c8798142802f3c340a78dee801b0004023813f0c0202f4004800d1f46064c0e1400d80020c5a004c00102260862000c0bd022600040048047077a15341df8003184640dc1a940018012005c0068059230e00240009121027100360048017002602f422080a10226003200bc23b005a) (ReplayFast.packedGroup 1 0x4800100060142000c191001202840518003000e0014000800900a600c4253400980020482003c005128206044944001814202a40008055000b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32133 : (runProg 6 (evenMask 217) (s32133,get4 s32133 0) p32133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h24 h60 h63 h64 h78 h79 h80 h84 h88 h103 h104 h107 h108 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32133 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4030,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),Z5017,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,(R (R Z6404 u24 24) u88 88),Z1847,Z1847⟩,⟨Z2786,Z7498,Z2786,Z2786⟩⟩,⟨⟨(R Z190 u84 84),Z4406,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1323,(R Z5270 u79 79),Z1323,Z1323⟩,⟨(R Z2107 u43 43),(R Z6756 u104 104),(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨Z2997,(R (R Z7634 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z446 65),Z4694,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5567,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2328 109),(R (R Z6959 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3355,(R Z7707 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z4860 u103 103),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5764 u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2555 113),Z7160,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3690,Z7837,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4104,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,Z5052,Z1140,Z1140⟩,⟨Z1936,(R (R Z6474 u24 24) u88 88),Z1936,Z1936⟩,⟨(R (R Z2838 u103 103) u127 127),Z7522,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z263,Z4493,Z263,Z263⟩,⟨Z1354,(R Z5303 u79 79),Z1354,Z1354⟩,⟨Z2152,Z6812,Z2152,Z2152⟩,⟨(R u60 Z3067 60),(R (R (R Z7653 u24 24) u88 88) u108 108),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z505,(R Z4743 u103 103),Z505,Z505⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5615,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2361 109),(R Z6985 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3510,Z7727,Z3510,Z3510⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4923 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5818 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2615 113),(R (R Z7228 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4216 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1186,(R Z5226 u79 79),Z1186,Z1186⟩,⟨(R Z1976 u104 104),Z6546,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2887 u104 104),(R Z7566 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z310,Z4536,Z310,Z310⟩,⟨Z1388,Z5464,Z1388,Z1388⟩,⟨(R (R u107 Z2236 107) u108 108),Z6834,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R Z3183 u61 61),(R (R (R Z7671 u24 24) u88 88) u108 108),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4782 u79 79),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1500,Z5667,Z1500,Z1500⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7021 u64 64) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3572,Z7754,Z3572,Z3572⟩⟩,⟨⟨(R u20 Z944 20),Z4959,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1761,(R Z6000 u104 104),Z1761,Z1761⟩,⟨(R u113 Z2708 113),Z7251,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4314,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1267 29),(R Z5248 u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2038,(R Z6644 u108 108),Z2038,Z2038⟩,⟨(R u60 Z2958 60),Z7586,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 Z364 16),Z4607,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1409,Z5521,Z1409,Z1409⟩,⟨(R u45 Z2303 45),(R Z6866 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3310,Z7688,Z3310,Z3310⟩⟩,⟨⟨Z593,Z4829,Z593,Z593⟩,⟨(R u93 Z1535 93),Z5715,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2516 113),(R (R Z7115 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3635,(R (R Z7800 u104 104) u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u20 Z999 20),Z4987,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1823,Z6170,Z1823,Z1823⟩,⟨Z2764,(R Z7319 u64 64),Z2764,Z2764⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4055 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,Z5024,Z1095,Z1095⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6450 u24 24) u88 88),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u63 Z2796 63),(R (R (R Z7504 u24 24) u88 88) u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z194,Z4430,Z194,Z194⟩,⟨Z1333,(R (R Z5277 u79 79) u103 103),Z1333,Z1333⟩,⟨(R u109 (R u107 Z2121 107) 109),(R Z6772 u108 108),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7638 u24 24) u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u14 Z465 14),Z4702,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1440,Z5593,Z1440,Z1440⟩,⟨(R u45 Z2332 45),Z6969,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3424,(R Z7712 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u16 Z782 16),Z4871,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1654 u88 88),Z5772,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2574,Z7183,Z2574,Z2574⟩,⟨Z3708,(R Z7842 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4195 u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1144 u88 88),(R Z5211 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1945,(R (R Z6482 u24 24) u88 88),Z1945,Z1945⟩,⟨Z2843,(R Z7532 u108 108),Z2843,Z2843⟩⟩,⟨⟨Z285,Z4498,Z285,Z285⟩,⟨Z1358,Z5426,Z1358,Z1358⟩,⟨Z2161,(R (R Z6819 u24 24) u88 88),Z2161,Z2161⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7659 u24 24) u64 64) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4749,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1487 93),(R Z5627 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2384 45),Z6989,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3530,(R Z7734 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u20 Z894 20),(R Z4927 u79 79),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1733,Z5845,Z1733,Z1733⟩,⟨(R u60 Z2645 60),(R (R Z7233 u24 24) u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4223 u79 79) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,(R Z5231 u79 79),Z1193,Z1193⟩,⟨Z1987,(R Z6576 u108 108),Z1987,Z1987⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z7570 u24 24) u88 88) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z332,Z4547,Z332,Z332⟩,⟨Z1392,Z5469,Z1392,Z1392⟩,⟨(R (R u107 Z2240 107) u108 108),Z6842,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3206,(R (R Z7675 u24 24) u88 88),Z3206,Z3206⟩⟩,⟨⟨Z567,Z4804,Z567,Z567⟩,⟨(R u29 Z1504 29),Z5675,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),Z7028,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3591,(R Z7762 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z981,Z4968,Z981,Z981⟩,⟨(R Z1786 u43 43),Z6020,(R Z1786 u43 43),(R Z1786 u43 43)⟩,⟨Z2731,(R (R Z7265 u104 104) u108 108),Z2731,Z2731⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4330,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),(R Z5253 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2042,Z6664,Z2042,Z2042⟩,⟨Z2965,Z7599,Z2965,Z2965⟩⟩,⟨⟨Z380,(R Z4631 u103 103),Z380,Z380⟩,⟨Z1413,(R Z5534 u103 103),Z1413,Z1413⟩,⟨(R u109 Z2315 109),Z6901,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3314 u127 127),Z7692,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4838,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1556 29),Z5723,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2521 113),(R Z7121 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3645,(R Z7806 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u20 Z1009 20),Z4997,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1827,Z6222,Z1827,Z1827⟩,⟨Z2773,(R (R (R Z7342 u24 24) u64 64) u88 88),Z2773,Z2773⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4070,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1118 u24 24),(R Z5031 u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6458 u24 24) u88 88),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u63 Z2805 63),(R (R Z7508 u24 24) u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4450,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1344,(R Z5283 u79 79),Z1344,Z1344⟩,⟨Z2139,(R (R Z6794 u24 24) u88 88),Z2139,Z2139⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7642 u24 24) u64 64) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u14 Z476 14),Z4715,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5603,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3454,(R (R Z7717 u64 64) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4881 u103 103),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5791 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),(R Z7208 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4203 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1161,(R Z5215 u79 79),Z1161,Z1161⟩,⟨Z1967,(R (R (R Z6490 u24 24) u64 64) u88 88),Z1967,Z1967⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7549 u108 108),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),Z4519,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1374,Z5436,Z1374,Z1374⟩,⟨Z2182,(R (R Z6823 u24 24) u88 88),Z2182,Z2182⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7663 u24 24) u88 88) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z534 u43 43),(R Z4772 u79 79),(R Z534 u43 43),(R Z534 u43 43)⟩,⟨(R u93 Z1491 93),Z5643,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2397 45),Z7003,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3543,(R (R Z7741 u104 104) u108 108),Z3543,Z3543⟩⟩,⟨⟨(R Z930 u84 84),(R Z4932 u79 79),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1752,Z5966,Z1752,Z1752⟩,⟨Z2660,(R Z7240 u104 104),Z2660,Z2660⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4235 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1197 u88 88),(R Z5237 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2001,Z6588,Z2001,Z2001⟩,⟨(R u113 Z2928 113),(R (R Z7574 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4572,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1396,Z5479,Z1396,Z1396⟩,⟨Z2257,(R Z6849 u108 108),Z2257,Z2257⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7679 u24 24) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z574,Z4815,Z574,Z574⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5688,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2508 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3613,(R Z7773 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R Z985 u84 84),Z4975,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u107 Z1799 107),(R Z6100 u64 64),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2748,(R Z7275 u108 108),Z2748,Z2748⟩,Z3868⟩⟩,⟨⟨⟨Z172,Z4352,Z172,Z172⟩,⟨Z1304,(R Z5259 u79 79),Z1304,Z1304⟩,⟨Z2047,(R Z6724 u108 108),Z2047,Z2047⟩,⟨Z2989,(R Z7612 u108 108),Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4643 u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1417 60),Z5546,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2319 109),Z6911,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3327,(R Z7696 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4845,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5736,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2530 49),Z7128,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3672,(R Z7820 u108 108),Z3672,Z3672⟩⟩,⟨⟨(R (R u20 Z1015 20) u24 24),(R Z5004 u103 103),(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1831,(R Z6262 u104 104),Z1831,Z1831⟩,⟨Z2777,Z7364,Z2777,Z2777⟩,(R Z3982 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4094,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1128,Z5038,Z1128,Z1128⟩,⟨(R u109 Z1906 109),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7515 u108 108),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z247,Z4462,Z247,Z247⟩,⟨Z1348,(R (R Z5290 u79 79) u103 103),Z1348,Z1348⟩,⟨Z2146,Z6803,Z2146,Z2146⟩,⟨(R u60 Z3060 60),(R (R Z7646 u24 24) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z495,Z4739,Z495,Z495⟩,⟨(R u29 Z1470 29),(R Z5609 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2356 109),(R (R Z6978 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3460,Z7721,Z3460,Z3460⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4894,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5798,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),(R Z7214 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4210 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1171 u24 24),(R Z5222 u79 79),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1972 u104 104),Z6528,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2867,Z7555,Z2867,Z2867⟩⟩,⟨⟨(R Z299 u78 78),Z4527,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1382,Z5449,Z1382,Z1382⟩,⟨(R Z2186 u108 108),(R (R (R Z6828 u24 24) u64 64) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R (R Z7667 u24 24) u88 88) u108 108),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4776 u79 79) u103 103),Z546,Z546⟩,⟨(R u93 Z1496 93),(R Z5655 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u16 Z2453 16),(R Z7016 u108 108),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3566,(R (R Z7747 u64 64) u104 104),Z3566,Z3566⟩⟩,⟨⟨Z934,Z4955,Z934,Z934⟩,⟨Z1756,(R (R Z5984 u24 24) u88 88),Z1756,Z1756⟩,⟨(R Z2677 u84 84),Z7245,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4239 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,(R Z5242 u79 79),Z1254,Z1254⟩,⟨Z2033,(R Z6624 u104 104),Z2033,Z2033⟩,⟨Z2942,(R Z7580 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z357,(R Z4592 u103 103),Z357,Z357⟩,⟨Z1404,Z5492,Z1404,Z1404⟩,⟨(R u60 Z2262 60),(R Z6860 u104 104),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7683 u24 24) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z580,Z4822,Z580,Z580⟩,⟨(R u93 Z1528 93),(R Z5709 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2512 113),Z7103,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3619,(R Z7779 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u20 Z992 20),Z4982,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1819,Z6136,Z1819,Z1819⟩,⟨Z2753,Z7290,Z2753,Z2753⟩,Z3876⟩⟩,⟨⟨⟨Z180,Z4394,Z180,Z180⟩,⟨Z1315,(R Z5264 u79 79),Z1315,Z1315⟩,⟨Z2053,(R (R Z6736 u24 24) u88 88),Z2053,Z2053⟩,⟨(R Z2993 u124 124),(R Z7629 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4659,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1423 60),Z5555,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2323 109),(R (R Z6947 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3339,Z7702,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4852,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1580 93),Z5754,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2551 113),Z7139,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3682,(R (R Z7826 u64 64) u108 108),Z3682,Z3682⟩⟩,⟨⟨(R u29 Z1051 29),Z5012,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1835,(R (R Z6356 u24 24) u88 88),Z1835,Z1835⟩,⟨Z2782,(R (R Z7489 u24 24) u88 88),Z2782,Z2782⟩,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4032,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),Z5019,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,Z6416,Z1848,Z1848⟩,⟨Z2787,(R (R Z7501 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z191 u84 84),Z4414,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1328,(R Z5272 u79 79),Z1328,Z1328⟩,⟨(R u109 (R u107 Z2110 107) 109),(R Z6757 u108 108),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨(R Z2998 u124 124),(R (R (R Z7635 u24 24) u88 88) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4695,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1429 60),Z5577,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2329,(R Z6964 u108 108),Z2329,Z2329⟩,⟨Z3359,(R Z7708 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4863,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1639,(R Z5766 u103 103),Z1639,Z1639⟩,⟨(R u113 Z2556 113),(R Z7169 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3691,(R Z7839 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4106,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1141,(R Z5208 u79 79),Z1141,Z1141⟩,⟨Z1937,(R (R Z6476 u24 24) u88 88),Z1937,Z1937⟩,⟨(R (R Z2839 u103 103) u127 127),Z7525,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z267 14),Z4494,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1355,(R Z5305 u79 79),Z1355,Z1355⟩,⟨Z2157,Z6813,Z2157,Z2157⟩,⟨(R u60 Z3068 60),(R (R Z7654 u24 24) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z506 u78 78),Z4744,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1484 93),Z5620,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z6986,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3512,Z7730,Z3512,Z3512⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4924 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R Z5819 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2616 113),(R (R (R Z7230 u24 24) u88 88) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3756⟩⟩,⟨⟨⟨Z87,(R Z4218 u79 79),Z87,Z87⟩,⟨Z1187,(R (R Z5227 u79 79) u103 103),Z1187,Z1187⟩,⟨Z1978,Z6548,Z1978,Z1978⟩,⟨(R Z2888 u88 88),(R (R Z7567 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z320,Z4538,Z320,Z320⟩,⟨Z1389,(R Z5465 u103 103),Z1389,Z1389⟩,⟨(R (R u107 Z2237 107) u108 108),Z6839,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3195,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R Z559 u79 79),Z4800,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1501 29),Z5668,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7024,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3574,Z7756,Z3574,Z3574⟩⟩,⟨⟨(R u20 Z945 20),Z4961,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1762,(R Z6004 u108 108),Z1762,Z1762⟩,⟨(R u113 Z2714 113),Z7254,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4318,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1278,(R Z5249 u79 79),Z1278,Z1278⟩,⟨Z2039,(R Z6648 u108 108),Z2039,Z2039⟩,⟨(R u60 Z2959 60),Z7588,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z366,Z4615,Z366,Z366⟩,⟨Z1410,Z5527,Z1410,Z1410⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6869,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7689 u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z594,Z4831,Z594,Z594⟩,⟨Z1553,(R Z5717 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2517 113),(R (R Z7116 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3637,(R (R Z7801 u104 104) u108 108),Z3637,Z3637⟩⟩,⟨⟨(R u20 Z1003 20),Z4989,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1824,(R (R Z6186 u24 24) u88 88),Z1824,Z1824⟩,⟨Z2768,(R (R Z7337 u24 24) u88 88),Z2768,Z2768⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4056 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,Z5025,Z1114,Z1114⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6452 u24 24) u88 88),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2797,(R (R (R Z7505 u24 24) u88 88) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z221 65),Z4434,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1335,(R Z5278 u79 79),Z1335,Z1335⟩,⟨(R u109 (R u107 Z2122 107) 109),Z6774,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7639 u24 24) u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u14 Z466 14),Z4703,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1442,Z5594,Z1442,Z1442⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6971 u24 24) u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3427,(R Z7713 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u16 Z784 16),Z4872,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1655 u80 80),Z5779,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2578 49),Z7185,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3710,(R Z7847 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4198 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1145 u88 88),(R Z5212 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1946,(R (R Z6484 u24 24) u88 88),Z1946,Z1946⟩,⟨Z2846,Z7533,Z2846,Z2846⟩⟩,⟨⟨Z286,Z4506,Z286,Z286⟩,⟨Z1359,Z5433,Z1359,Z1359⟩,⟨Z2162,(R (R Z6820 u24 24) u88 88),Z2162,Z2162⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R (R Z7660 u24 24) u88 88) u104 104) u108 108),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4769 u79 79),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1488 93),(R Z5630 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6990,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3531,Z7735,Z3531,Z3531⟩⟩,⟨⟨(R u20 Z896 20),(R Z4928 u79 79),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1735,Z5848,Z1735,Z1735⟩,⟨(R u60 (R u20 Z2646 20) 60),(R (R Z7234 u24 24) u88 88),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4226 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1194,(R Z5233 u79 79),Z1194,Z1194⟩,⟨Z1996,Z6578,Z1996,Z1996⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R (R Z7571 u24 24) u88 88) u108 108),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4559 u103 103),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1393,Z5471,Z1393,Z1393⟩,⟨(R u107 Z2241 107),Z6845,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3207,(R (R Z7676 u24 24) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z569,Z4808,Z569,Z569⟩,⟨(R u29 Z1505 29),Z5676,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),Z7034,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3593,(R Z7768 u64 64),Z3593,Z3593⟩⟩,⟨⟨Z982,Z4969,Z982,Z982⟩,⟨(R Z1787 u43 43),(R (R Z6054 u24 24) u88 88),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2734,(R Z7266 u104 104),Z2734,Z2734⟩,Z3861⟩⟩,⟨⟨⟨Z139,Z4334,Z139,Z139⟩,⟨(R u93 Z1292 93),(R Z5254 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2043,Z6680,Z2043,Z2043⟩,⟨Z2978,(R Z7606 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4632 u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1414,Z5537,Z1414,Z1414⟩,⟨(R u109 Z2316 109),Z6903,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7693,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4840,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5727 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2525 49),Z7122,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3647,(R (R Z7807 u64 64) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R (R u20 Z1011 20) u24 24),Z4998,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1828,Z6224,Z1828,Z1828⟩,⟨Z2774,(R Z7345 u104 104),Z2774,Z2774⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4074,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1119 u24 24),(R Z5032 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6460 u24 24) u88 88),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u63 Z2807 63),(R (R Z7509 u24 24) u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4451,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1345,(R (R Z5285 u79 79) u103 103),Z1345,Z1345⟩,⟨Z2140,Z6795,Z2140,Z2140⟩,⟨(R u60 Z3054 60),(R (R Z7643 u24 24) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4734 u79 79),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5604,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2337 45),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3455,Z7718,Z3455,Z3455⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4884,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5792 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),Z7209,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4206 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,(R Z5217 u79 79),Z1167,Z1167⟩,⟨Z1968,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1968,Z1968⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7551 u64 64) u108 108),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4522 u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1375,Z5438,Z1375,Z1375⟩,⟨(R Z2183 u108 108),(R (R Z6824 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7664 u24 24) u88 88) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z536 u43 43),(R Z4773 u79 79),(R Z536 u43 43),(R Z536 u43 43)⟩,⟨(R u93 Z1492 93),Z5645,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7009 u104 104) u108 108),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3559,(R Z7742 u104 104),Z3559,Z3559⟩⟩,⟨⟨(R Z931 u84 84),(R Z4933 u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1753,Z5974,Z1753,Z1753⟩,⟨Z2666,(R Z7241 u108 108),Z2666,Z2666⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4236 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1198 u88 88),(R Z5238 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2003,(R (R Z6604 u104 104) u108 108),Z2003,Z2003⟩,⟨(R u113 Z2933 113),(R (R Z7575 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4575,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1400,(R Z5483 u103 103),Z1400,Z1400⟩,⟨(R u60 Z2258 60),(R Z6855 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7680 u24 24) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),Z4816,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1509 29),Z5698,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),Z7092,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3614,(R Z7774 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R Z986 u84 84),Z4977,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u107 Z1800 107),(R (R Z6122 u24 24) u88 88),(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨Z2749,Z7278,Z2749,Z2749⟩,Z3873⟩⟩,⟨⟨⟨Z174,Z4362,Z174,Z174⟩,⟨Z1307,(R (R Z5260 u79 79) u103 103),Z1307,Z1307⟩,⟨Z2049,Z6725,Z2049,Z2049⟩,⟨Z2990,Z7618,Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4654,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u20 Z1418 20),Z5547,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2320 109),Z6914,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3333,(R Z7697 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4849,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1567 29),Z5743,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),(R Z7130 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3675,(R Z7821 u108 108),Z3675,Z3675⟩⟩,⟨⟨Z1042,Z5005,Z1042,Z1042⟩,⟨Z1832,(R Z6266 u108 108),Z1832,Z1832⟩,⟨Z2778,(R (R Z7370 u104 104) u108 108),Z2778,Z2778⟩,(R Z3983 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4096,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1131,Z5040,Z1131,Z1131⟩,⟨(R u109 Z1917 109),(R (R (R Z6468 u24 24) u88 88) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2835 u127 127),Z7516,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u14 Z256 14),Z4470,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1349,(R Z5293 u79 79),Z1349,Z1349⟩,⟨Z2149,(R (R Z6806 u24 24) u88 88),Z2149,Z2149⟩,⟨(R u60 Z3061 60),(R (R Z7648 u24 24) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z499,Z4740,Z499,Z499⟩,⟨(R u29 Z1473 29),Z5610,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),(R (R Z6979 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3462,(R Z7722 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4896,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5807,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),Z7216,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4211 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1172 u24 24),(R Z5223 u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1973 u104 104),Z6534,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2868,Z7558,Z2868,Z2868⟩⟩,⟨⟨Z300,Z4533,Z300,Z300⟩,⟨Z1383,Z5454,Z1383,Z1383⟩,⟨Z2187,(R Z6831 u104 104),Z2187,Z2187⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (R Z7668 u24 24) u88 88) u108 108),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4777 u79 79),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1497 93),Z5658,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2456 u64 64),(R Z7017 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3568,(R Z7748 u108 108),Z3568,Z3568⟩⟩,⟨⟨Z936,Z4956,Z936,Z936⟩,⟨Z1758,Z5990,Z1758,Z1758⟩,⟨(R (R Z2678 u84 84) u124 124),Z7246,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4245 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),(R Z5243 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2034,(R Z6630 u108 108),Z2034,Z2034⟩,⟨Z2946,(R Z7581 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z358 16),Z4595,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1406,Z5499,Z1406,Z1406⟩,⟨(R Z2264 u43 43),(R (R Z6862 u64 64) u104 104),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3304,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3304,Z3304⟩⟩,⟨⟨(R u16 Z582 16),Z4824,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1530 93),Z5710,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2513 113),(R (R Z7107 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3620,(R Z7793 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u20 Z993 20),(R Z4983 u103 103),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1820,(R Z6138 u104 104),Z1820,Z1820⟩,⟨Z2754,(R Z7291 u64 64),Z2754,Z2754⟩,Z3877⟩⟩,⟨⟨⟨Z182,Z4402,Z182,Z182⟩,⟨Z1316,(R Z5266 u79 79),Z1316,Z1316⟩,⟨Z2055,Z6748,Z2055,Z2055⟩,⟨(R Z2994 u124 124),Z7630,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u1 Z421 1),Z4666,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u20 Z1424 20),(R Z5559 u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2324 109),(R Z6952 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3351,(R Z7704 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4854,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1581 93),Z5756,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),(R Z7149 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3684,(R Z7827 u108 108),Z3684,Z3684⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5013 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,(R Z6374 u108 108),Z1836,Z1836⟩,⟨Z2783,Z7490,Z2783,Z2783⟩,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4042,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1088 93),(R Z5021 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1854,(R Z6422 u108 108),Z1854,Z1854⟩,⟨(R u63 Z2789 63),(R (R Z7502 u24 24) u88 88),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R Z192 u84 84),Z4422,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1329,(R Z5273 u79 79),Z1329,Z1329⟩,⟨(R u109 Z2115 109),Z6759,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2999,(R (R (R Z7636 u24 24) u88 88) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z455,Z4696,Z455,Z455⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5579,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2330 45),Z6965,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3385,(R Z7709 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4866,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1645,Z5769,Z1645,Z1645⟩,⟨(R u113 Z2557 113),Z7177,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3704,Z7840,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4114,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1142 u88 88),(R Z5209 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1940,(R (R Z6478 u24 24) u88 88),Z1940,Z1940⟩,⟨Z2840,Z7528,Z2840,Z2840⟩⟩,⟨⟨Z276,Z4495,Z276,Z276⟩,⟨Z1356,(R Z5308 u79 79),Z1356,Z1356⟩,⟨Z2158,Z6815,Z2158,Z2158⟩,⟨(R u60 Z3072 60),(R (R Z7655 u24 24) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4746,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1485 93),Z5621,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2381 u78 78),Z6987,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3527,(R Z7731 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4925 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,(R Z5828 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2617 113),(R (R (R Z7231 u24 24) u88 88) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3758⟩⟩,⟨⟨⟨Z88,(R Z4219 u79 79),Z88,Z88⟩,⟨Z1190,(R Z5228 u79 79),Z1190,Z1190⟩,⟨Z1983,(R Z6572 u104 104),Z1983,Z1983⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7568 u24 24) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z321,Z4539,Z321,Z321⟩,⟨Z1390,Z5466,Z1390,Z1390⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6840 u104 104),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3197,(R (R Z7673 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z565,Z4802,Z565,Z565⟩,⟨(R u29 Z1502 29),Z5670,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z7025,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3575,Z7757,Z3575,Z3575⟩⟩,⟨⟨Z979,Z4962,Z979,Z979⟩,⟨Z1763,Z6006,Z1763,Z1763⟩,⟨(R u113 Z2719 113),Z7259,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4322,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),(R (R Z5250 u79 79) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2040,Z6656,Z2040,Z2040⟩,⟨(R u60 Z2961 60),Z7591,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4623 u103 103),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1411,Z5532,Z1411,Z1411⟩,⟨(R u109 Z2313 109),Z6871,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7690 u108 108),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z599,Z4833,Z599,Z599⟩,⟨(R u29 Z1554 29),Z5720,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3642,(R Z7803 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u20 Z1004 20),Z4991,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1825,(R (R Z6188 u24 24) u88 88),Z1825,Z1825⟩,⟨Z2771,(R (R Z7338 u24 24) u88 88),Z2771,Z2771⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1116 u24 24),Z5027,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1867 u104 104),(R (R Z6454 u24 24) u88 88),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2802 63),(R (R Z7506 u24 24) u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4438 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1336,(R Z5280 u79 79),Z1336,Z1336⟩,⟨Z2136,Z6775,Z2136,Z2136⟩,⟨(R u107 Z3041 107),(R (R Z7640 u24 24) u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u14 Z471 14),Z4704,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1445,Z5598,Z1445,Z1445⟩,⟨(R u45 Z2334 45),(R (R Z6972 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3451,(R Z7715 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u16 Z785 16),Z4874,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5781,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),(R (R Z7203 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4199 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1147 u88 88),(R Z5213 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1948,(R (R Z6486 u24 24) u88 88),Z1948,Z1948⟩,⟨Z2852,Z7536,Z2852,Z2852⟩⟩,⟨⟨Z289,Z4514,Z289,Z289⟩,⟨Z1360,Z5434,Z1360,Z1360⟩,⟨Z2171,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2171,Z2171⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7661 u24 24) u88 88) u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z512,(R Z4770 u79 79),Z512,Z512⟩,⟨(R u93 Z1489 93),Z5633,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),(R Z6994 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3536,Z7738,Z3536,Z3536⟩⟩,⟨⟨Z926,(R (R Z4929 u79 79) u103 103),Z926,Z926⟩,⟨Z1736,Z5864,Z1736,Z1736⟩,⟨(R u20 Z2647 20),(R (R Z7235 u24 24) u88 88),(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4227 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1195 u88 88),(R Z5235 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1998,Z6580,Z1998,Z1998⟩,⟨(R u113 Z2921 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4569,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1394,Z5474,Z1394,Z1394⟩,⟨(R u60 Z2254 60),(R Z6847 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3208,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u16 Z570 16),Z4809,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5682 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2506 113),(R Z7035 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3594,(R (R Z7769 u104 104) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R Z983 u84 84),(R Z4971 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1788,(R (R Z6056 u24 24) u88 88),Z1788,Z1788⟩,⟨Z2743,(R Z7272 u108 108),Z2743,Z2743⟩,Z3864⟩⟩,⟨⟨⟨Z141,Z4336,Z141,Z141⟩,⟨(R u93 Z1293 93),(R Z5256 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2044,Z6704,Z2044,Z2044⟩,⟨Z2979,(R Z7608 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4634 u103 103),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u20 Z1415 20),Z5540,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2317 109),Z6904,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3316 u124 124),Z7694,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4841 u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1564 29),(R Z5730 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),Z7124,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3651,(R (R Z7814 u64 64) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z1013 20),Z5002,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1829,(R (R Z6246 u24 24) u88 88),Z1829,Z1829⟩,⟨Z2775,(R Z7346 u108 108),Z2775,Z2775⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4078,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1120,(R Z5034 u103 103),Z1120,Z1120⟩,⟨(R u45 Z1873 45),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2817,(R (R Z7510 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z239 65),Z4452,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1346,(R (R Z5287 u79 79) u103 103),Z1346,Z1346⟩,⟨Z2144,Z6800,Z2144,Z2144⟩,⟨(R u60 Z3055 60),(R (R (R Z7644 u24 24) u88 88) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z488,Z4736,Z488,Z488⟩,⟨(R (R Z1464 u84 84) u124 124),Z5606,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6976 u24 24) u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3456,Z7719,Z3456,Z3456⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4885,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5794 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),Z7210,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4207 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1169 u24 24),(R Z5218 u79 79),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1969,(R Z6504 u104 104),Z1969,Z1969⟩,⟨(R (R Z2865 u24 24) u64 64),Z7552,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4523 u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1380,Z5439,Z1380,Z1380⟩,⟨(R Z2184 u108 108),(R (R Z6825 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7665 u24 24) u88 88) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z541,(R Z4774 u79 79),Z541,Z541⟩,⟨(R u93 Z1493 93),Z5648,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7010 u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3563,(R Z7744 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R Z932 u84 84),(R Z4935 u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1754,Z5978,Z1754,Z1754⟩,⟨(R Z2675 u124 124),Z7242,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4237 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1199 u88 88),(R (R Z5239 u79 79) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2031,(R Z6608 u104 104),Z2031,Z2031⟩,⟨(R u113 Z2934 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z353,Z4583,Z353,Z353⟩,⟨Z1401,(R Z5486 u103 103),Z1401,Z1401⟩,⟨(R u60 Z2259 60),(R (R Z6856 u104 104) u108 108),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7681 u24 24) u64 64) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4818 u103 103),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5700,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2510 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3615,(R (R Z7775 u64 64) u104 104),Z3615,Z3615⟩⟩,⟨⟨Z988,Z4980,Z988,Z988⟩,⟨(R Z1814 u103 103),(R (R Z6124 u24 24) u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2750,Z7280,Z2750,Z2750⟩,Z3874⟩⟩,⟨⟨⟨Z176,Z4370,Z176,Z176⟩,⟨Z1309,(R Z5261 u79 79),Z1309,Z1309⟩,⟨Z2051,Z6728,Z2051,Z2051⟩,⟨Z2991,Z7619,Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4655,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1420 60),Z5549,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2321 109),(R (R Z6920 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3335,(R Z7698 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4850,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5745,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2549 113),Z7131,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3677,(R (R Z7822 u64 64) u108 108),Z3677,Z3677⟩⟩,⟨⟨(R u29 Z1044 29),Z5007,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,Z6350,Z1833,Z1833⟩,⟨Z2780,(R Z7379 u108 108),Z2780,Z2780⟩,(R Z3984 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4102,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1138,Z5047,Z1138,Z1138⟩,⟨(R Z1920 u103 103),(R (R Z6470 u24 24) u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2836 u103 103),Z7517,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u14 Z261 14),Z4474,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1352,(R Z5294 u79 79),Z1352,Z1352⟩,⟨Z2150,Z6807,Z2150,Z2150⟩,⟨(R u60 Z3062 60),(R (R Z7649 u24 24) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z500,Z4741,Z500,Z500⟩,⟨(R u29 Z1474 29),Z5612,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),Z6982,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3465,Z7723,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4899,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5809,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),(R Z7220 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4212 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1173 u24 24),(R Z5224 u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1974 u104 104),(R Z6542 u108 108),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2871,Z7564,Z2871,Z2871⟩⟩,⟨⟨Z308,Z4534,Z308,Z308⟩,⟨Z1384,Z5455,Z1384,Z1384⟩,⟨(R u107 Z2233 107),(R Z6832 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R Z7669 u24 24) u88 88) u108 108),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4779 u79 79),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1498 93),Z5661,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7019 u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3569,(R Z7749 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u20 Z941 20),Z4957,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1759,Z5994,Z1759,Z1759⟩,⟨(R (R Z2679 u84 84) u124 124),Z7248,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4246 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1261 29),(R Z5245 u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2035,(R Z6632 u108 108),Z2035,Z2035⟩,⟨(R u60 Z2947 60),Z7582,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z360,Z4596,Z360,Z360⟩,⟨Z1407,Z5501,Z1407,Z1407⟩,⟨(R u45 Z2297 45),(R Z6863 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3305,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3305,Z3305⟩⟩,⟨⟨(R u16 Z583 16),Z4827,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1531 93),Z5712,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3632,(R (R Z7797 u104 104) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u20 Z997 20),Z4984,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1821,Z6154,Z1821,Z1821⟩,⟨Z2762,(R (R Z7308 u24 24) u88 88),Z2762,Z2762⟩,Z3878⟩⟩,⟨⟨⟨Z185,Z4403,Z185,Z185⟩,⟨Z1321,(R Z5268 u79 79),Z1321,Z1321⟩,⟨Z2056,(R (R Z6752 u24 24) u88 88),Z2056,Z2056⟩,⟨(R Z2995 u124 124),(R Z7632 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4667,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1426 60),(R Z5561 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2325 109),Z6953,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,(R (R Z7705 u104 104) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z729 16),Z4855,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1590 93),Z5757,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),(R Z7152 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3688,(R Z7830 u108 108),Z3688,Z3688⟩⟩,⟨⟨(R u93 Z1076 93),Z5014,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z6378,Z1837,Z1837⟩,⟨Z2784,Z7495,Z2784,Z2784⟩,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4054 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1091,Z5022,Z1091,Z1091⟩,⟨Z1860,Z6426,Z1860,Z1860⟩,⟨(R u63 Z2795 63),(R (R Z7503 u24 24) u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z193 u84 84),Z4426,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1330,(R Z5275 u79 79),Z1330,Z1330⟩,⟨(R u109 Z2116 109),Z6768,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7637 u24 24) u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z459,Z4701,Z459,Z459⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5587,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2331 45),Z6968,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3422,(R Z7710 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4869,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5770,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R Z7181 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3707,(R Z7841 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4194 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1143 u88 88),(R Z5210 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1943,(R (R Z6480 u24 24) u88 88),Z1943,Z1943⟩,⟨Z2841,(R Z7530 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z277,Z4496,Z277,Z277⟩,⟨Z1357,Z5421,Z1357,Z1357⟩,⟨Z2160,(R (R Z6818 u24 24) u88 88),Z2160,Z2160⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7658 u24 24) u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z508 u78 78),Z4747,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1486 93),Z5623,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,Z6988,Z2382,Z2382⟩,⟨Z3528,(R Z7733 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z883,(R Z4926 u79 79),Z883,Z883⟩,⟨Z1730,(R Z5830 u103 103),Z1730,Z1730⟩,⟨Z2628,(R (R Z7232 u24 24) u88 88),Z2628,Z2628⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4222 u79 79) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1192,(R Z5230 u79 79),Z1192,Z1192⟩,⟨Z1984,(R Z6574 u108 108),Z1984,Z1984⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7569 u24 24) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z329,Z4546,Z329,Z329⟩,⟨Z1391,Z5468,Z1391,Z1391⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6841 u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3205,(R (R Z7674 u24 24) u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u16 Z566 16),Z4803,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5672 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R Z7026 u64 64),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3589,(R Z7758 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z980,Z4964,Z980,Z980⟩,⟨Z1765,Z6008,Z1765,Z1765⟩,⟨(R u113 Z2726 113),Z7262,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4326,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),(R Z5251 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,Z6660,Z2041,Z2041⟩,⟨(R u60 Z2962 60),(R Z7598 u108 108),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4630 u103 103),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1412,Z5533,Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R (R Z6889 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7691,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z605,Z4836,Z605,Z605⟩,⟨(R u29 Z1555 29),Z5721,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),Z7118,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3644,(R Z7805 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u20 Z1005 20),(R Z4994 u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1826,Z6212,Z1826,Z1826⟩,⟨Z2772,(R (R Z7341 u24 24) u88 88),Z2772,Z2772⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4066,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1117 u24 24),(R Z5029 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1868 u108 108),(R (R Z6456 u24 24) u88 88),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2804 63),(R (R Z7507 u24 24) u88 88),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4442,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1342,(R Z5281 u79 79),Z1342,Z1342⟩,⟨Z2138,Z6793,Z2138,Z2138⟩,⟨(R u107 Z3045 107),(R (R Z7641 u24 24) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u14 Z472 14),Z4714,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1451,Z5601,Z1451,Z1451⟩,⟨(R u45 Z2335 45),(R (R Z6973 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3452,(R Z7716 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u16 Z787 16),(R Z4879 u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5784,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),Z7204,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4202 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1148,(R (R Z5214 u79 79) u103 103),Z1148,Z1148⟩,⟨Z1949,(R (R Z6488 u24 24) u88 88),Z1949,Z1949⟩,⟨(R Z2861 u64 64),(R Z7546 u108 108),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z292,Z4518,Z292,Z292⟩,⟨Z1368,(R Z5435 u103 103),Z1368,Z1368⟩,⟨Z2180,(R (R (R Z6822 u24 24) u88 88) u108 108),Z2180,Z2180⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7662 u24 24) u88 88) u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z518,(R Z4771 u79 79),Z518,Z518⟩,⟨(R u93 Z1490 93),Z5634,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6995,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3540,(R Z7740 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z927,(R Z4930 u79 79),Z927,Z927⟩,⟨Z1749,Z5962,Z1749,Z1749⟩,⟨(R u60 (R u20 Z2648 20) 60),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4234 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),(R Z5236 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1999,Z6586,Z1999,Z1999⟩,⟨(R u113 Z2927 113),(R (R Z7573 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4571,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1395,Z5476,Z1395,Z1395⟩,⟨(R u60 Z2256 60),(R Z6848 u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3209,(R (R Z7678 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u16 Z572 16),Z4811,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1507 29),(R Z5685 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),(R Z7036 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3596,(R Z7770 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R Z984 u84 84),Z4974,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1789 u43 43),Z6080,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2744,(R Z7273 u108 108),Z2744,Z2744⟩,Z3866⟩⟩,⟨⟨⟨Z163,Z4350,Z163,Z163⟩,⟨(R u93 Z1299 93),(R Z5258 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2046,(R (R Z6719 u24 24) u88 88),Z2046,Z2046⟩,⟨Z2982,(R Z7609 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4635 u103 103),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1416,(R Z5543 u103 103),Z1416,Z1416⟩,⟨(R u109 Z2318 109),(R Z6910 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3323,Z7695,Z3323,Z3323⟩⟩,⟨⟨(R Z615 u108 108),Z4844,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1565 29),Z5733,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),Z7125,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3671,(R Z7818 u108 108),Z3671,Z3671⟩⟩,⟨⟨(R (R u20 Z1014 20) u24 24),Z5003,(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨Z1830,Z6254,Z1830,Z1830⟩,⟨Z2776,Z7350,Z2776,Z2776⟩,(R Z3981 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4080,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1121 u24 24),Z5037,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1905 109),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2820,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2820,Z2820⟩⟩,⟨⟨Z244,Z4454,Z244,Z244⟩,⟨Z1347,(R (R Z5288 u79 79) u103 103),Z1347,Z1347⟩,⟨Z2145,Z6801,Z2145,Z2145⟩,⟨(R u60 Z3056 60),(R (R (R Z7645 u24 24) u88 88) u108 108),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z489,Z4737,Z489,Z489⟩,⟨(R (R Z1465 u84 84) u124 124),Z5608,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6977 u24 24) u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3458,Z7720,Z3458,Z3458⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4887,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5797,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),Z7212,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4209 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1170 u24 24),(R Z5220 u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1971 u104 104),(R Z6508 u108 108),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7554,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z4526,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1381,Z5441,Z1381,Z1381⟩,⟨(R Z2185 u108 108),(R (R Z6826 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3158,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u107 Z542 107),(R Z4775 u79 79),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1494 93),Z5653,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,(R Z7013 u104 104),Z2435,Z2435⟩,⟨Z3564,(R Z7745 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R Z933 u84 84),Z4953,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1755,(R (R Z5982 u24 24) u88 88),Z1755,Z1755⟩,⟨(R (R Z2676 u84 84) u124 124),Z7243,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4238 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1200,(R Z5240 u79 79),Z1200,Z1200⟩,⟨Z2032,(R Z6620 u104 104),Z2032,Z2032⟩,⟨(R u113 Z2939 113),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4591 u103 103),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1402,Z5489,Z1402,Z1402⟩,⟨(R u60 Z2261 60),(R Z6857 u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7682 u24 24) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z578 16),Z4821,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1527 93),Z5708,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2511 113),(R Z7099 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3617,(R Z7776 u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u20 Z991 20),Z4981,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1818,Z6134,Z1818,Z1818⟩,⟨Z2752,Z7284,Z2752,Z2752⟩,Z3875⟩⟩,⟨⟨⟨Z178,Z4374,Z178,Z178⟩,⟨Z1310,(R Z5263 u79 79),Z1310,Z1310⟩,⟨Z2052,Z6729,Z2052,Z2052⟩,⟨Z2992,Z7620,Z2992,Z2992⟩⟩,⟨⟨Z406,Z4656,Z406,Z406⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5554,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2322 109),(R Z6925 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3337,Z7699,Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4851 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5753 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2550 113),(R Z7138 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3680,(R Z7824 u108 108),Z3680,Z3680⟩⟩,⟨⟨(R u29 Z1050 29),Z5010,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1834,(R (R Z6354 u24 24) u88 88),Z1834,Z1834⟩,⟨Z2781,(R Z7380 u108 108),Z2781,Z2781⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨Z35,Z4103,Z35,Z35⟩,⟨Z1139,Z5049,Z1139,Z1139⟩,⟨Z1924,(R (R Z6472 u24 24) u88 88),Z1924,Z1924⟩,⟨(R (R Z2837 u103 103) u127 127),Z7519,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z262 14),Z4486,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1353,(R Z5296 u79 79),Z1353,Z1353⟩,⟨Z2151,(R Z6810 u104 104),Z2151,Z2151⟩,⟨(R u60 Z3066 60),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z501,Z4742,Z501,Z501⟩,⟨(R u29 Z1477 29),Z5613,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),(R Z6984 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3508,Z7724,Z3508,Z3508⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4922 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5812,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2614 113),Z7221,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4214 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1174,(R Z5225 u79 79),Z1174,Z1174⟩,⟨Z1975,(R Z6544 u108 108),Z1975,Z1975⟩,⟨Z2877,(R Z7565 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z309,Z4535,Z309,Z309⟩,⟨Z1385,Z5459,Z1385,Z1385⟩,⟨(R u107 Z2235 107),Z6833,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z7670 u24 24) u88 88) u108 108),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4780 u79 79),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1499 93),(R Z5664 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z7020 u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3570,(R Z7751 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u20 Z943 20),(R Z4958 u103 103),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1760,Z5996,Z1760,Z1760⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7250 u108 108),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4247 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1266 29),(R Z5247 u79 79),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2036,(R Z6636 u108 108),Z2036,Z2036⟩,⟨(R u60 Z2950 60),Z7583,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u16 Z362 16),Z4603,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1408,Z5516,Z1408,Z1408⟩,⟨(R u45 Z2298 45),(R Z6865 u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3306,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u16 Z584 16),Z4828,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1533 93),Z5713,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3633,(R (R Z7798 u104 104) u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u20 Z998 20),Z4986,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1822,Z6156,Z1822,Z1822⟩,⟨Z2763,Z7314,Z2763,Z2763⟩,Z3879⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4404,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1322,(R (R Z5269 u79 79) u103 103),Z1322,Z1322⟩,⟨Z2083,Z6753,Z2083,Z2083⟩,⟨(R Z2996 u124 124),(R (R Z7633 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4693,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1427 20),(R Z5564 u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2326 109),(R Z6958 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3353,(R Z7706 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z750 u13 13),Z4857,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1606,(R Z5763 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2554 113),(R Z7155 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3689,(R (R Z7831 u64 64) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u93 Z1077 93),Z5016,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,(R (R Z6402 u24 24) u88 88),Z1838,Z1838⟩,⟨Z2785,Z7496,Z2785,Z2785⟩,Z4008⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32133 ok32133)
