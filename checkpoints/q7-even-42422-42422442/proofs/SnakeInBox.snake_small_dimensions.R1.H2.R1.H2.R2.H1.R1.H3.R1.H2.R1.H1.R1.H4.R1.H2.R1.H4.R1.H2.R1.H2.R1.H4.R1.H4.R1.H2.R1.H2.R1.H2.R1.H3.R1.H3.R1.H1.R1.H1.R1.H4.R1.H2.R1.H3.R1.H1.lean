import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s28225 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227975) (lf 90117) (lf 90117)) (node (lf 3825606695) (lf 7084333436405832597532) (lf 3825606695) (lf 3825606695)) (node (lf 12027736542807803314182) (lf 1130512370469748792) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925315) (lf 6494001601647080685604) (lf 1925315) (lf 1925315))) (node (node (lf 4899086345) (lf 13087408144) (lf 4899086345) (lf 4899086345)) (node (lf 61026049810471) (lf 698140414741495816) (lf 61026049810471) (lf 61026049810471)) (node (lf 7315529803) (lf 8559928836122088685576) (lf 7315529803) (lf 7315529803)) (node (lf 1648386740300103782) (lf 7674737355146901635140) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 26939175854093) (lf 810742501865848876) (lf 26939175854093) (lf 26939175854093)) (node (lf 103916265447589) (lf 1130533258372415502) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544182333624451366932) (lf 91268860657676) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 8523800691)) (node (node (lf 117657878806662) (lf 9371909838938003128336) (lf 117657878806662) (lf 117657878806662)) (node (lf 4094009373) (lf 15838961772) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 17181212708) (lf 1827027) (lf 1827027)) (lf 3285391))) (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 10920940896786848202760) (lf 7084333437505344225310) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 48933703852103) (lf 1044942876092203076) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676933) (lf 1153030367264423972) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 11543085091) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 1130517864806744072) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966988999) (lf 7969732104954111623176) (lf 14966988999) (lf 14966988999)) (node (lf 16040960233) (lf 1153051260267364422) (lf 16040960233) (lf 16040960233))) (node (node (lf 97316511015049) (lf 963880284506996808) (lf 97316511015049) (lf 97316511015049)) (node (lf 3422871575) (lf 972862741596012564) (lf 3422871575) (lf 3422871575)) (node (lf 65426915254343) (lf 91268994875406) (lf 65426915254343) (lf 65426915254343)) (lf 16577798329)) (node (node (lf 121508719730837) (lf 116558836432926) (lf 121508719730837) (lf 121508719730837)) (node (lf 516127) (lf 891802896575283236) (lf 516127) (lf 516127)) (node (lf 8523620447) (lf 129754184122416) (lf 8523620447) (lf 8523620447)) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416781) (lf 9371729710346070769708) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485877828) (lf 1130533262130511942) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 8781478932684030279718) (lf 15638257863) (lf 15638257863))) (node (node (lf 6346382602072256233604) (lf 14362894422) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 10403020812) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071978770662473870) (lf 8707655911099364409352) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 17248886961)) (node (node (lf 10134659219) (lf 123154966773776) (lf 10134659219) (lf 10134659219)) (node (lf 516157) (lf 1130511268676403222) (lf 516157) (lf 516157)) (node (lf 135804653068487) (lf 7674728318260832927758) (lf 135804653068487) (lf 135804653068487)) (lf 1153055660596461752)) (node (node (lf 999903581552459926) (lf 117659421818926) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047702576) (lf 972868789379727398) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332690018385) (lf 127556503011396) (lf 53332690018385) (lf 53332690018385)) (lf 3490079))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 130304812884133) (lf 7822320306140008218676) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 140754334449752) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 7674728336952530599984) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956875) (lf 774706001822973982) (lf 9731956875) (lf 9731956875)) (node (lf 1089970077883973778) (lf 1062934733606715404) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728595) (lf 1153030365385375752) (lf 1728595) (lf 1728595)) (lf 9224480056519836713138)) (node (node (lf 117108525670533) (lf 7895981161854204739600) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056383) (lf 12349300792) (lf 2056383) (lf 2056383)) (node (lf 119311441764553) (lf 17181098006) (lf 119311441764553) (lf 119311441764553)) (lf 9408965512754617893054)) (node (node (lf 1026919682631049378) (lf 123158724870216) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1728707) (lf 891809493645049904) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 129756868477016) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522875)))) (node (node (node (node (lf 286731) (lf 3457353) (lf 286731) (lf 286731)) (node (lf 7046897703) (lf 9371756723147742019612) (lf 7046897703) (lf 7046897703)) (node (lf 15503794375) (lf 1130533261190987832) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 8560036937906308562980) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900799099506311300) (lf 878297594512916496) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91277957943850287122169894) (lf 738675560167014408) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7315529797) (lf 96766150443016) (lf 7315529797) (lf 7315529797)) (node (lf 16040943791) (lf 7969930296323065118788) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398543) (lf 963864884028997667) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702591025301) (lf 698140415546802196) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 127552744914956) (lf 119311307415701) (lf 119311307415701)) (lf 17114783987)) (node (node (lf 237595) (lf 98966515908636) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 16846323828) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 118758396592166) (lf 1728715) (lf 1728715)) (lf 3416479))) (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (node (lf 3154468875) (lf 7822284265248361283614) (lf 3154468875) (lf 3154468875)) (node (lf 48933166964745) (lf 1130534361507938372) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 1153049058962374692) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957921293) (lf 12080144436) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 1130531058946473992) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730767) (lf 6789149491433807593480) (lf 16040730767) (lf 16040730767)) (lf 16040927441)) (node (node (lf 114908697043081) (lf 963886881576763476) (lf 114908697043081) (lf 114908697043081)) (node (lf 11437512784544570687526) (lf 1130533258775068692) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 103367511432038939215151174) (lf 114358739402766) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17248985273)) (node (node (lf 990895282651873420) (lf 95669054717996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341855) (lf 1130533259848810532) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 17181311024) (lf 8523603999) (lf 8523603999)) (lf 3178773))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 90673421184014633310388236) (lf 8265006130714777223212) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128106595147973) (lf 1130522267685158992) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 1153030367398641702) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907278172292) (lf 15033983072) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953460911) (lf 1130494775330652172) (lf 12953460911) (lf 12953460911)) (node (lf 6510223377) (lf 7231952413996934955016) (lf 6510223377) (lf 6510223377)) (lf 1153052362330144944)) (node (node (lf 7748434236364146507923) (lf 7895909104260166680592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516139) (lf 1130531059885998102) (lf 516139) (lf 516139)) (node (lf 9076798002144061571222) (lf 114359142055956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7852630077)) (node (node (lf 319523) (lf 109963242962996) (lf 319523) (lf 319523)) (node (lf 9445602264933595545776) (lf 1062940781927301158) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 193520556818512) (lf 118760544075846) (lf 193520556818512) (lf 193520556818512)) (lf 3375405))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 8707655931444491223180) (lf 7896161332227578953792) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906121) (lf 1130537662458789992) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 1153030368069730352) (lf 1941613) (lf 1941613))) (node (node (lf 10671497359) (lf 810734798842003486) (lf 10671497359) (lf 10671497359)) (node (lf 64324987412517) (lf 1107970729880502284) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916691) (lf 1153035862943596552) (lf 14295916691) (lf 14295916691)) (lf 7852564533)) (node (node (lf 954848892909928580) (lf 7379481334988652527632) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1400987) (lf 16845930564) (lf 1400987) (lf 1400987)) (node (lf 15101272277) (lf 1153040261929697302) (lf 15101272277) (lf 15101272277)) (lf 17249067233)) (node (node (lf 385063) (lf 139652204838996) (lf 385063) (lf 385063)) (node (lf 125908377215173) (lf 1130522265537675312) (lf 125908377215173) (lf 125908377215173)) (node (lf 843811) (lf 17181638744) (lf 843811) (lf 843811)) (lf 3440961)))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 1138821) (lf 1138821)) (node (lf 7046832165) (lf 9371810766343270563868) (lf 7046832165) (lf 7046832165)) (node (lf 14430036103) (lf 140754334187576) (lf 14430036103) (lf 14430036103)) (node (lf 7047258149) (lf 1153018272636338212) (lf 7047258149) (lf 7047258149))) (node (node (lf 109960827576452) (lf 900827137522073616) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318524477583) (lf 792718755695558664) (lf 97318524477583) (lf 97318524477583)) (node (lf 1495254455284219972) (lf 114358336749576) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 2089199) (lf 8560262135479863541828) (lf 2089199) (lf 2089199))) (node (node (lf 44533509398537) (lf 900815587817930787) (lf 44533509398537) (lf 44533509398537)) (node (lf 9002857885867424759972) (lf 1130493676355878932) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 6493992581253686394892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577781975)) (node (node (lf 1269907) (lf 117658213859356) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 2097307) (lf 12684992669) (lf 12684992669)) (node (lf 1663131) (lf 135251071254566) (lf 1663131) (lf 1663131)) (lf 3178761))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 11611234443) (lf 9371846796239801221150) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 1107993270875504708) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 7674638259462424887334) (lf 7047274567) (lf 7047274567))) (node (node (lf 80999653353768227677749252) (lf 13087801408) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189365777) (lf 1130537656016338952) (lf 26941189365777) (lf 26941189365777)) (node (lf 14966907023) (lf 8560036922513145774088) (lf 14966907023) (lf 14966907023)) (lf 16040730801)) (node (node (lf 936828446616682632) (lf 86871082516496) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11437512784544167936022) (lf 140754333892628) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 119311441748119) (lf 130851414065166) (lf 119311441748119) (lf 119311441748119)) (lf 17248887001)) (node (node (lf 10551816850382935736334) (lf 116559775957036) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819226783) (lf 1130500274633703462) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 127555697705016) (lf 15101321375) (lf 15101321375)) (lf 3440925))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 7379562416274619760686) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906183) (lf 1044953871208480856) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076870068535266164902) (lf 1153051258119880742) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 25840603766799) (lf 878288799225069596) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686289) (lf 1130504670935449612) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 7305793433487435923464) (lf 14027399313) (lf 14027399313)) (lf 1153051262549885104)) (node (node (lf 46732801122323) (lf 6641539514444890226704) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564861) (lf 1130538756467507222) (lf 1564861) (lf 1564861)) (node (lf 1777753) (lf 7231871355800711905300) (lf 1777753) (lf 1777753)) (lf 1720444884563640382)) (node (node (lf 1368227) (lf 139650057355316) (lf 1368227) (lf 1368227)) (node (lf 1153027620096901296) (lf 1130537658029604902) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 141302345490641) (lf 118761215164496) (lf 141302345490641) (lf 141302345490641)) (lf 3359023))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 9371909869724328706120) (lf 1433647) (lf 1433647)) (node (lf 8560262138234951729288) (lf 1071986464089030764) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693613) (lf 8707908134668730171440) (lf 7315693613) (lf 7315693613))) (node (node (lf 11745222795) (lf 954849988058832926) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 738675560569667598) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 8781695088973470040072) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16443662517)) (node (node (lf 1237015) (lf 7379508356586416799760) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 13959299099) (lf 1548349) (lf 1548349)) (node (lf 778315) (lf 107763145932836) (lf 778315) (lf 778315)) (lf 17248821441)) (node (node (lf 126455515504802) (lf 6346391615862070296604) (lf 126455515504802) (lf 126455515504802)) (node (lf 1026937276696404162) (lf 1130533260654116912) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1990885) (lf 130857722298476) (lf 1990885) (lf 1990885)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 3825606665) (lf 7084324430306089467934) (lf 3825606665) (lf 3825606665)) (node (lf 44535120453701) (lf 1130517868833275972) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 8560172045895129923620) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 10940022812) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 882790748243132424) (lf 131403384971407) (lf 131403384971407)) (node (lf 1495254455284170764) (lf 17180983304) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 16040943791) (lf 8707800060372300988486) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389090457605750792) (lf 963875884313002048) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9002857885867424645268) (lf 1130500273425743892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 8707800028486463782924) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249001705)) (node (node (lf 1279055281468424212) (lf 95668115193886) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362592303) (lf 1130500274499485732) (lf 4362592303) (lf 4362592303)) (node (lf 14832803997) (lf 108863462883376) (lf 14832803997) (lf 14832803997)) (lf 3326217))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 9371954882630858309662) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 972886377069330459) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 7231952430489609371686) (lf 7986798663) (lf 7986798663))) (node (node (lf 86321394720901) (lf 14227767363) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362477613) (lf 140754333794312) (lf 4362477613) (lf 4362477613)) (node (lf 999913480043151502) (lf 7305703361494888349704) (lf 999913480043151502) (lf 999913480043151502)) (lf 17248919761)) (node (node (lf 936845489248239752) (lf 105562780467216) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 532537) (lf 738675561106538518) (lf 532537) (lf 532537)) (node (lf 119311441649815) (lf 7674593210272011567118) (lf 119311441649815) (lf 119311441649815)) (lf 1153056760913527000)) (node (node (lf 86441664369572064459407374) (lf 98967723868206) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 1130511269750145062) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 17181376568) (lf 2089183) (lf 2089183)) (lf 3359007))) (node (node (node (lf 2617319431) (lf 3195253) (lf 2617319431) (lf 2617319431)) (node (lf 103915728511141) (lf 9371846805035894243374) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035269) (lf 1098997066737025112) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 7969822198936891752496) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961448974183116652550) (lf 864780749122306076) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 434227) (lf 972862741059141644) (lf 434227) (lf 434227)) (node (lf 15101206729) (lf 1153029265873731592) (lf 15101206729) (lf 15101206729)) (lf 16577896691)) (node (node (lf 99516339626131) (lf 9371657637358869921808) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056381) (lf 11141341222) (lf 2056381) (lf 2056381)) (node (lf 53332287332425) (lf 108861718052886) (lf 53332287332425) (lf 53332287332425)) (lf 9445881521099734106334)) (node (node (lf 3557138469) (lf 123158187999296) (lf 3557138469) (lf 3557138469)) (node (lf 680003) (lf 828759098861748272) (lf 680003) (lf 680003)) (node (lf 141302345441489) (lf 134154378182736) (lf 141302345441489) (lf 141302345441489)) (lf 3424567))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 26941189316623) (lf 698136016694919176) (lf 26941189316623) (lf 26941189316623)) (node (lf 876619) (lf 140754334679156) (lf 876619) (lf 876619)) (node (lf 130307833233580) (lf 1153056756349190192) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11745353871) (lf 1144001175226966046) (lf 11745353871) (lf 11745353871)) (node (lf 101716973740197) (lf 1130511268139532302) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 78074720927756) (lf 48933972254741) (lf 48933972254741)) (lf 134705544077493)) (node (node (lf 118208171532423) (lf 9371810759746200797200) (lf 118208171532423) (lf 118208171532423)) (node (lf 532541) (lf 14496784472) (lf 532541) (lf 532541)) (node (lf 1810643) (lf 127554355527716) (lf 1810643) (lf 1810643)) (lf 3195139)) (node (node (lf 3288653861) (lf 9371657643955939688476) (lf 3288653861) (lf 3288653861)) (node (lf 1026937276495052932) (lf 140749300785200) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990887) (lf 17181818990) (lf 1990887) (lf 1990887)) (lf 3293509))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 286725) (lf 286725)) (node (lf 3288653833) (lf 8264925057125391384604) (lf 3288653833) (lf 3288653833)) (node (lf 98531217821732469624815622) (lf 1130522266074546232) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 6789149506826970382372) (lf 1925283) (lf 1925283))) (node (node (lf 9740205138888510980100) (lf 734172510832263184) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026049810447) (lf 1130485978969063432) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436432397) (lf 81372987424776) (lf 5436432397) (lf 5436432397)) (node (lf 1648378493627318318) (lf 7969885260326791331908) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 44531361898509) (lf 864785697394393132) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447573) (lf 1071941932995690510) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308434414017740820) (lf 96766418878476) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 69826975162455)) (node (node (lf 117658348609670) (lf 86871887822876) (lf 117658348609670) (lf 117658348609670)) (node (lf 499757) (lf 16846258284) (lf 499757) (lf 499757)) (node (lf 1827019) (lf 96768163708966) (lf 1827019) (lf 1827019)) (lf 3293443))) (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 10920940896786848186376) (lf 7379481342685233922078) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 57729796874311) (lf 1130531062973005892) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 8560262117887677497380) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 11543273516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 972862740790706184) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040730823) (lf 8560027915313891016712) (lf 16040730823) (lf 16040730823)) (node (lf 17248936173) (lf 1153040265822011472) (lf 17248936173) (lf 17248936173))) (node (node (lf 114908697059465) (lf 1144024264971190307) (lf 114908697059465) (lf 114908697059465)) (node (lf 7986372631) (lf 1130522263658627092) (lf 7986372631) (lf 7986372631)) (node (lf 48934106488855) (lf 96766553096206) (lf 48934106488855) (lf 48934106488855)) (lf 16577667257)) (node (node (lf 846763051944411276) (lf 117658348077086) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1040447) (lf 972867689868099620) (lf 1040447) (lf 1040447)) (node (lf 6510338079) (lf 130853695766576) (lf 6510338079) (lf 6510338079)) (lf 3408145))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 7379508371979579588652) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135164195684672269221896) (lf 1130534361642156102) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 1153022670817132582) (lf 15638257831) (lf 15638257831))) (node (node (lf 702640716170477700) (lf 15033172003) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 97318524526737) (lf 738675560435449868) (lf 97318524526737) (lf 97318524526737)) (node (lf 1712209) (lf 8781442887394336833544) (lf 1712209) (lf 1712209)) (lf 15638077617)) (node (node (lf 14161191059) (lf 139647641436176) (lf 14161191059) (lf 14161191059)) (node (lf 499755) (lf 972862741730230294) (lf 499755) (lf 499755)) (node (lf 135804116066455) (lf 1153035863346249742) (lf 135804116066455) (lf 135804116066455)) (lf 2089211)) (node (node (lf 999903581552459918) (lf 123156980039726) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047669808) (lf 1130522264866586662) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 135253084520516) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522847))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 9371846808334429126708) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668971721) (lf 1062977065811017832) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040960235) (lf 8560172052492199690288) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 878296495940796446) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 1130533258238197772) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 7969930263337716285448) (lf 5839167571) (lf 5839167571)) (lf 2007157)) (node (node (lf 117110136348821) (lf 9371720687753653223440) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466539) (lf 16845832248) (lf 1466539) (lf 1466539)) (node (lf 14564384981) (lf 7231862349700968775702) (lf 14564384981) (lf 14564384981)) (lf 2105599)) (node (node (lf 1026915284114751620) (lf 139651399532616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 1130512369932877872) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909264) (lf 130856380121176) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3350935)))) (node (node (node (node (lf 548875) (lf 3375437) (lf 548875) (lf 548875)) (node (lf 7046750217) (lf 7379562406379015110684) (lf 7046750217) (lf 7046750217)) (node (lf 13490512007) (lf 1130534360702631992) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 1153012775078117412) (lf 7315726437) (lf 7315726437))) (node (node (lf 900799099506311300) (lf 900799095143424016) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318524510375) (lf 1130493675550572552) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436383245) (lf 101164197019656) (lf 5436383245) (lf 5436383245)) (node (lf 17114718439) (lf 8560226106682844512324) (lf 17114718439) (lf 17114718439))) (node (node (lf 26939175837705) (lf 963864884029186092) (lf 26939175837705) (lf 26939175837705)) (node (lf 103915996881045) (lf 1130485979774369812) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206597) (lf 129751768203276) (lf 134705007206597) (lf 134705007206597)) (lf 16577880279)) (node (node (lf 253979) (lf 105563585773596) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 16510050422) (lf 12953559197) (lf 12953559197)) (node (lf 2056403) (lf 127554489745446) (lf 2056403) (lf 2056403)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7181033515) (lf 8265006123018195828766) (lf 7181033515) (lf 7181033515)) (node (lf 57729259986953) (lf 1098986071620747332) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 1153051257985663012) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1946296333) (lf 13087703092) (lf 1946296333) (lf 1946296333)) (node (lf 1450033) (lf 1062934733338279944) (lf 1450033) (lf 1450033)) (node (lf 16040681671) (lf 7231871349203642138632) (lf 16040681671) (lf 16040681671)) (lf 16040927409)) (node (node (lf 114910844559501) (lf 1008923970718318659) (lf 114910844559501) (lf 114910844559501)) (node (lf 11437512784544570687510) (lf 1098963531162615828) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 103366625961301253300994070) (lf 118756785979406) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16443580633)) (node (node (lf 8117414155484147122316) (lf 98967589650476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 1130537657895387172) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 108863999754296) (lf 15101321431) (lf 15101321431)) (lf 3277077))) (node (node (node (lf 13221601413) (lf 3162479) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 9371810775139363586092) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 110514274869385) (lf 1044949473161969744) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 1153035864956862502) (lf 16577781959) (lf 16577781959))) (node (node (lf 774704907479523460) (lf 17046683683) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879702673) (lf 792718755963994124) (lf 11879702673) (lf 11879702673)) (node (lf 53331750363153) (lf 7305739390291907379208) (lf 53331750363153) (lf 53331750363153)) (lf 1071986469257216176)) (node (node (lf 1220629) (lf 9371648630159615164432) (lf 1220629) (lf 1220629)) (node (lf 516123) (lf 1098963531296833558) (lf 516123) (lf 516123)) (node (lf 9076770979996205891734) (lf 118757188632596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 25502318652)) (node (node (lf 352291) (lf 116560312827956) (lf 352291) (lf 352291)) (node (lf 1153027620231151800) (lf 1130533259983028262) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 193520556769360) (lf 127556637229126) (lf 193520556769360) (lf 193520556769360)) (lf 3391789))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488486540) (lf 9371900858127027437632) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560262142083443769540) (lf 1108013062084804712) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 893035) (lf 1153035865627951152) (lf 893035) (lf 893035))) (node (node (lf 11745239183) (lf 864780749256523806) (lf 11745239183) (lf 11745239183)) (node (lf 31339638464533) (lf 140747891376140) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 8560262102494514708488) (lf 16309215443) (lf 16309215443)) (lf 7852433461)) (node (node (lf 954862087519248530) (lf 7822203192758487072784) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 2056363) (lf 13288128539) (lf 2056363) (lf 2056363)) (node (lf 14564368585) (lf 91270471270436) (lf 14564368585) (lf 14564368585)) (lf 17249067201)) (node (node (lf 3154436103) (lf 123159664394326) (lf 3154436103) (lf 3154436103)) (node (lf 117111478853765) (lf 1044931880975925296) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 129757942218856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473729)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 3825508361) (lf 9371846795140289593372) (lf 3825508361) (lf 3825508361)) (node (lf 15503777927) (lf 891820483057057819) (lf 15503777927) (lf 15503777927)) (node (lf 7852630117) (lf 7969822192339821985828) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 954852740864573456) (lf 1138699) (lf 1138699)) (node (lf 131403519221927) (lf 1130500272620437512) (lf 131403519221927) (lf 131403519221927)) (node (lf 1495239061718728716) (lf 118756383326216) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 17114718383) (lf 1153040265016705092) (lf 17114718383) (lf 17114718383))) (node (node (lf 10035244958226898321416) (lf 900827139535339566) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9002857885867424759956) (lf 747682760227078164) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117540287063797563540) (lf 1153011673955860492) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1144050111280365782)) (node (node (lf 1269899) (lf 123155772080156) (lf 1269899) (lf 1269899)) (node (lf 864795044384964764) (lf 2097403) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 9224371956932425629850) (lf 17181229094) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211529))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 7896161313535881281566) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 1130538759554515012) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 7969786164642314584102) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720907) (lf 13422362691) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362477615) (lf 1107970729612066824) (lf 4362477615) (lf 4362477615)) (node (lf 16040648847) (lf 1153012773199069192) (lf 16040648847) (lf 16040648847)) (lf 17248919785)) (node (node (lf 7674638247921714299016) (lf 94567664025616) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1515577) (lf 10066550806) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 135249460641806) (lf 122610110881991) (lf 122610110881991)) (lf 17248886969)) (node (node (lf 10551960965571011592206) (lf 117659287601196) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325167) (lf 828753601303609382) (lf 17114325167) (lf 17114325167)) (node (lf 1827031) (lf 129754720993336) (lf 1827031) (lf 1827031)) (lf 3473693))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 7822284274044454305838) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502125705) (lf 1130531064315183192) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 7231952435987167510576) (lf 1908841) (lf 1908841))) (node (node (lf 25840603750411) (lf 774708756574732316) (lf 25840603750411) (lf 25840603750411)) (node (lf 12953460881) (lf 882790748511567884) (lf 12953460881) (lf 12953460881)) (node (lf 1843409) (lf 7674728314962298044424) (lf 1843409) (lf 1843409)) (lf 7986913395)) (node (node (lf 29139004465157) (lf 7084261372214724771856) (lf 29139004465157) (lf 29139004465157)) (node (lf 1548467) (lf 11006148635) (lf 1548467) (lf 1548467)) (node (lf 53332287348821) (lf 7674728321559367811092) (lf 53332287348821) (lf 53332287348821)) (lf 1720444884563509310)) (node (node (lf 1400995) (lf 109964048269376) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 1130538757541249062) (lf 565315) (lf 565315)) (node (lf 123709890961617) (lf 127557308317776) (lf 123709890961617) (lf 123709890961617)) (lf 3391797))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349415) (lf 9371909876321398472788) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443769480) (lf 1130537662727225452) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 892973) (lf 8781695110963702595632) (lf 892973) (lf 892973))) (node (node (lf 96217938911367) (lf 963857187447529502) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 747682759824424974) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 9003056017858387312648) (lf 1744981) (lf 1744981)) (lf 16443547861)) (node (node (lf 2080563219) (lf 7379562399781945344016) (lf 2080563219) (lf 2080563219)) (node (lf 4362575925) (lf 13959913552) (lf 4362575925) (lf 4362575925)) (node (lf 778267) (lf 108862657576996) (lf 778267) (lf 778267)) (lf 17248821441)) (node (node (lf 1035923583015338118) (lf 7084261378811794538524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 954873085387358340) (lf 1130534360165761072) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1876163) (lf 135255768875116) (lf 1876163) (lf 1876163)) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 1204359) (lf 1204359)) (node (lf 7046897713) (lf 7379472335485979164702) (lf 7046897713) (lf 7046897713)) (node (lf 48933166964805) (lf 972885277557686299) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 9076680879959936892964) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 10469531676) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 1130511267736879112) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027415751) (lf 6125057697579801018376) (lf 14027415751) (lf 14027415751)) (node (lf 17114718439) (lf 1153035867104346182) (lf 17114718439) (lf 17114718439))) (node (node (lf 10035389090457605734408) (lf 963875879145463872) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3825623063) (lf 1130504671472320532) (lf 3825623063) (lf 3825623063)) (node (lf 9003002018649834291348) (lf 1153049057351761932) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17249001689)) (node (node (lf 1279055281468424204) (lf 98966650126366) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4362592287) (lf 828752501791981604) (lf 4362592287) (lf 4362592287)) (node (lf 123160135106716) (lf 114361021104176) (lf 123160135106716) (lf 123160135106716)) (lf 3195149))) (node (node (node (lf 2483200005) (lf 3162467) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 7084333445201925619756) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 1130522267014070342) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 7969822193439333613606) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743109) (lf 14228676692) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702993) (lf 698136016963354636) (lf 3288702993) (lf 3288702993)) (node (lf 1071971074081079438) (lf 7674638242969750470664) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 17248919729)) (node (node (lf 1204243) (lf 109960827043856) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 1130494776001740822) (lf 4362543157) (lf 4362543157)) (node (lf 135804250415255) (lf 6789194530728616263694) (lf 135804250415255) (lf 135804250415255)) (lf 1153056760913526968)) (node (node (lf 105014031999119) (lf 105564793733166) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806208975238779568176) (lf 891803996086911014) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826975) (lf 108864805060676) (lf 1826975) (lf 1826975)) (lf 3408159))) (node (node (node (lf 4764803079) (lf 3309941) (lf 4764803079) (lf 4764803079)) (node (lf 97318390243469) (lf 9371900848231422787630) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 1130537661385048152) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908965) (lf 8560118009296671146032) (lf 1908965) (lf 1908965))) (node (node (lf 9961448981879698046982) (lf 900827138327379996) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12148170899) (lf 1130522263121756172) (lf 12148170899) (lf 12148170899)) (node (lf 123709085524113) (lf 7674737322161552801800) (lf 123709085524113) (lf 123709085524113)) (lf 16443662547)) (node (node (lf 117108525670547) (lf 6420241635954756255760) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564851) (lf 16845684774) (lf 1564851) (lf 1564851)) (node (lf 1549287205854937160) (lf 114359276273686) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 9445881521099734106302)) (node (node (lf 99517413499013) (lf 139650862661696) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 1130504673351368752) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005191888) (lf 135253889826896) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3359035))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 61026184060967) (lf 1130481580922486792) (lf 61026184060967) (lf 61026184060967)) (node (lf 614411) (lf 76974940848136) (lf 614411) (lf 614411)) (node (lf 1957999) (lf 8560172056890246201400) (lf 1957999) (lf 1957999))) (node (node (lf 6420178585566483398790) (lf 1144021518340046878) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973740181) (lf 972862741193359374) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610133) (lf 81373255860236) (lf 64327403610133) (lf 64327403610133)) (lf 1103514964915290292)) (node (node (lf 86871553228934) (lf 7822320286348798918672) (lf 86871553228934) (lf 86871553228934)) (node (lf 4094074925) (lf 16846094424) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 129753378816036) (lf 1810635) (lf 1810635)) (lf 3219847)) (node (node (lf 3825524773) (lf 7379472334386467536924) (lf 3825524773) (lf 3825524773)) (node (lf 1630279) (lf 140754334122032) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 135256305746036) (lf 1892547) (lf 1892547)) (lf 3342661))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 548869) (lf 548869)) (node (lf 7046832167) (lf 9371729701549977747484) (lf 7046832167) (lf 7046832167)) (node (lf 12027736550504384708614) (lf 1044936279022436408) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990851) (lf 7231871364596804927524) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499207) (lf 774708755769425936) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026049777679) (lf 10402988040) (lf 61026049777679) (lf 61026049777679)) (node (lf 7315480645) (lf 90169080578056) (lf 7315480645) (lf 7315480645)) (node (lf 17114718443) (lf 8560181070686570725444) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175854089) (lf 900814494413422636) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973625493) (lf 1130534357884059662) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 114358605185036) (lf 134704470319301) (lf 134704470319301)) (lf 8523800679)) (node (node (lf 963857191810515078) (lf 94568469331996) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499741) (lf 15973179502) (lf 499741) (lf 499741)) (node (lf 2056415) (lf 101166210285606) (lf 2056415) (lf 2056415)) (lf 3318163))) (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 9371729702649489375262) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 1062957274601717828) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 1153040262869221412) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 13087637548) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 1130522262853320712) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027382927) (lf 1153011673687425032) (lf 14027382927) (lf 14027382927)) (node (lf 16040960177) (lf 1153049061915164752) (lf 16040960177) (lf 16040960177))) (node (node (lf 114910844559503) (lf 1144024269602144328) (lf 114910844559503) (lf 114910844559503)) (node (lf 7986274327) (lf 1044920335634071572) (lf 7986274327) (lf 7986274327)) (node (lf 65426915254295) (lf 101164599672846) (lf 65426915254295) (lf 65426915254295)) (lf 17248985321)) (node (node (lf 990878240020267148) (lf 123155906297886) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228243487) (lf 1044925283906158628) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 134152230699056) (lf 8523604055) (lf 8523604055)) (lf 3457297))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 90671650296583557193433100) (lf 7822230229749414133804) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912455614661) (lf 1107994367903711259) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 7674728331454972461094) (lf 16577847527) (lf 16577847527))) (node (node (lf 774698310208405636) (lf 15033720928) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702701) (lf 1130493675819008012) (lf 11879702701) (lf 11879702701)) (node (lf 6510223433) (lf 9076590792574226530312) (lf 6510223433) (lf 6510223433)) (lf 17248690353)) (node (node (lf 12013723795) (lf 5829873768000938803216) (lf 12013723795) (lf 12013723795)) (node (lf 499739) (lf 1130522263792844822) (lf 499739) (lf 499739)) (node (lf 9076798002144061571270) (lf 90169885884436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056435)) (node (node (lf 8191210140077751713934) (lf 139649654702126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197695665) (lf 1044926383417786406) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457315920) (lf 17181474884) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457321))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 8265042170506912530496) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311039013001) (lf 1130533264412213352) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943787) (lf 1153029268558086192) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 783715955963707422) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579221) (lf 1071941932861472780) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430150867) (lf 8560226073697495678984) (lf 14430150867) (lf 14430150867)) (lf 7852679253)) (node (node (lf 117110136283269) (lf 6641611572038928285712) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466523) (lf 13153894427) (lf 1466523) (lf 1466523)) (node (lf 15101272279) (lf 8560027923010472411158) (lf 15101272279) (lf 15101272279)) (lf 17249067233)) (node (node (lf 1026919682161262724) (lf 117661971955796) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5704851525) (lf 936845489918836784) (lf 5704851525) (lf 5704851525)) (node (lf 1153045214430691536) (lf 134154915053656) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3375425)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606693) (lf 7896071240443822080028) (lf 3825606693) (lf 3825606693)) (node (lf 118210990497927) (lf 1130537659237564472) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852597349) (lf 7969786163542802956324) (lf 7852597349) (lf 7852597349))) (node (node (lf 109960357789828) (lf 900809545336029200) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318524510351) (lf 747682759421771784) (lf 97318524510351) (lf 97318524510351)) (node (lf 7315529741) (lf 107761266884616) (lf 7315529741) (lf 7315529741)) (node (lf 1958119) (lf 8707800059272789360708) (lf 1958119) (lf 1958119))) (node (node (lf 44531361882121) (lf 1144021519279570988) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322458773) (lf 10403086356) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 135249326424076) (lf 121510330671253) (lf 121510330671253)) (lf 17114783975)) (node (node (lf 1286299) (lf 109961632350236) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 16846340214) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 129753513033766) (lf 1728667) (lf 1728667)) (lf 3514795))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 9371810767442782191646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852101) (lf 1130537660042870852) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 6789194543922755797030) (lf 1892455) (lf 1892455))) (node (node (lf 3020038157) (lf 12885426211) (lf 3020038157) (lf 3020038157)) (node (lf 3288719405) (lf 1130533257969762312) (lf 3288719405) (lf 3288719405)) (node (lf 13624729743) (lf 7674593206973476683784) (lf 13624729743) (lf 13624729743)) (lf 17248936145)) (node (node (lf 114910844559497) (lf 1144031966183538774) (lf 114910844559497) (lf 114910844559497)) (node (lf 11437512781245633052694) (lf 1130537656821645332) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 103367511432038939215151126) (lf 127552879132686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16443580601)) (node (node (lf 1302559) (lf 105564659515436) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 140748495478820) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 114361557975096) (lf 1843423) (lf 1843423)) (lf 3375389))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238057828838834188) (lf 7084360467899201519662) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107132035271) (lf 1062963871671484496) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 8560262118987189125158) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 17046683715) (lf 1171471) (lf 1171471)) (node (lf 106114751766673) (lf 1130500272888872972) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206729) (lf 7969822176946659196936) (lf 15101206729) (lf 15101206729)) (lf 1153052362329948336)) (node (node (lf 29139004465171) (lf 6346391609265000529936) (lf 29139004465171) (lf 29139004465171)) (node (lf 417835) (lf 1130537656955863062) (lf 417835) (lf 417835)) (node (lf 9076798002144061472918) (lf 135249863294996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 25502253116)) (node (node (lf 417827) (lf 117659824472116) (lf 417827) (lf 417827)) (node (lf 1153027620231151792) (lf 1071947981182058534) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 123710025179345) (lf 135253218738246) (lf 123710025179345) (lf 123710025179345)) (lf 3440941))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 7896161336625625464904) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7969930299079227113608) (lf 1130538761970434152) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742765) (lf 8560262124484747264048) (lf 7315742765) (lf 7315742765))) (node (node (lf 96217938911371) (lf 864777994370547742) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 698139315632504846) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 1153040260990173192) (lf 14430134419) (lf 14430134419)) (lf 13724904574675183108148)) (node (node (lf 954862087049461892) (lf 9371729694952907980816) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056347) (lf 13288824902) (lf 2056347) (lf 2056347)) (node (lf 15101272265) (lf 96768029491236) (lf 15101272265) (lf 15101272265)) (lf 2105569)) (node (node (lf 6912598055) (lf 139652339056726) (lf 6912598055) (lf 6912598055)) (node (lf 125907571875973) (lf 1130531061630828592) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892581) (lf 135255500439656) (lf 1892581) (lf 1892581)) (lf 3506497)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 7046897701) (lf 9371900838335818137628) (lf 7046897701) (lf 7046897701)) (node (lf 8486466154191170060422) (lf 1130512371275055172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 8560118002699601379364) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 954870333050617872) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155279) (lf 828747552714588168) (lf 105015240155279) (lf 105015240155279)) (node (lf 1495254455284219916) (lf 127552476479496) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 1958063) (lf 7969930297422576746566) (lf 1958063) (lf 1958063))) (node (node (lf 10035389073414974177288) (lf 864790095440904244) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002839869819446395028) (lf 1130494775867523092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 1153012773467504652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17249001717)) (node (node (lf 1286173) (lf 139648446742556) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 747687708499165220) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 101166881374256) (lf 15101305045) (lf 15101305045)) (lf 3227913))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 11745452171) (lf 9371900839435329765406) (lf 11745452171) (lf 11745452171)) (node (lf 48933166948361) (lf 140754334285892) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986864231) (lf 8560081975002093977638) (lf 7986864231) (lf 7986864231))) (node (node (lf 95117487743115) (lf 13423370312) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288719377) (lf 1130538755527983112) (lf 3288719377) (lf 3288719377)) (node (lf 16040845455) (lf 6789194527430081380360) (lf 16040845455) (lf 16040845455)) (lf 15906709713)) (node (node (lf 936845489248256140) (lf 95667175669776) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4362543157) (lf 10403102742) (lf 4362543157) (lf 4362543157)) (node (lf 122610110881943) (lf 17181032462) (lf 122610110881943) (lf 122610110881943)) (lf 17248755897)) (node (node (lf 10551960982613777399830) (lf 123156845821996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325151) (lf 1130504672680280102) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 130854232637496) (lf 17114587351) (lf 17114587351)) (lf 3490077))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1006706695) (lf 1006706695)) (node (lf 95119232770189) (lf 8265006131814288850990) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 1130533263338471512) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621353597059760200) (lf 7305739412282139934768) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 25840603750407) (lf 878296495806578716) (lf 25840603750407) (lf 25840603750407)) (node (lf 864788446912544912) (lf 891797947766325260) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206673) (lf 7969876220142187741192) (lf 15101206673) (lf 15101206673)) (lf 7852679251)) (node (node (lf 46732801187861) (lf 7379409277394614468624) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548459) (lf 11007123492) (lf 1548459) (lf 1548459)) (node (lf 48934106603593) (lf 90170020102166) (lf 48934106603593) (lf 48934106603593)) (lf 1720444884026638398)) (node (node (lf 1466531) (lf 116561118134336) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 140748629696550) (lf 581699) (lf 581699)) (node (lf 141302345474265) (lf 129756331606096) (lf 141302345474265) (lf 141302345474265)) (lf 3424565))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349391) (lf 698134917183275016) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262142083443753096) (lf 140754334613612) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726061) (lf 9003056039848619868208) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671480967) (lf 963857187447791646) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337364) (lf 792718756098211854) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610195) (lf 9076842994153359736840) (lf 64327403610195) (lf 64327403610195)) (lf 16443547829)) (node (node (lf 5838725143) (lf 7822284257551779889168) (lf 5838725143) (lf 5838725143)) (node (lf 4362575917) (lf 16846028880) (lf 4362575917) (lf 4362575917)) (node (lf 1558297153620230170) (lf 114360215797796) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3162371)) (node (node (lf 126455045701766) (lf 7895918118056491204636) (lf 126455045701766) (lf 126455045701766)) (node (lf 1026930679425286276) (lf 1130537658700693552) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876131) (lf 17181802604) (lf 1876131) (lf 1876131)) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3277145) (lf 1335431) (lf 1335431)) (node (lf 7046832137) (lf 7895981169550786134046) (lf 7046832137) (lf 7046832137)) (node (lf 57729259987013) (lf 972885282054144068) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 1153029267752779812) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 10603749406) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 1130512367248523272) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730827) (lf 6493992579054663139336) (lf 16040730827) (lf 16040730827)) (node (lf 16040911023) (lf 8560262136579375169606) (lf 16040911023) (lf 16040911023))) (node (node (lf 79724190736521) (lf 1144019869408149568) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825524759) (lf 882790749048438804) (lf 3825524759) (lf 3825524759)) (node (lf 1761367) (lf 81373390077966) (lf 1761367) (lf 1761367)) (lf 17249001657)) (node (node (lf 103914386137229) (lf 105563719991326) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523358271) (lf 1130504672546062372) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 118759067680816) (lf 1826911) (lf 1826911)) (lf 3211535))) (node (node (node (lf 4630683653) (lf 3195235) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 7379481350381815316524) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874249) (lf 1044943975603830854) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 8560118003799113007142) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293082253) (lf 14362001443) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416605713) (lf 698139315498287116) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071978771065159822) (lf 7969786148149640167432) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 15906513073)) (node (node (lf 1543675923) (lf 116557896908816) (lf 1543675923) (lf 1543675923)) (node (lf 12953526453) (lf 1130500273559961622) (lf 12953526453) (lf 12953526453)) (node (lf 135804116164807) (lf 7674638246268285353998) (lf 135804116164807) (lf 135804116164807)) (lf 1108019664322756792)) (node (node (lf 855771350710796430) (lf 109962840309806) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806208975238779568176) (lf 1130512369261789222) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17114587295) (lf 114362363281476) (lf 17114587295) (lf 17114587295)) (lf 3440927))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (node (lf 130304007577765) (lf 9371909855430677545006) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906181) (lf 1108004263508508699) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241481) (lf 8707691961886615994416) (lf 15638241481) (lf 15638241481))) (node (node (lf 87420906365067) (lf 963856087935901724) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308936883) (lf 1044920335097200652) (lf 16308936883) (lf 16308936883)) (node (lf 14027399313) (lf 7969885227341442498568) (lf 14027399313) (lf 14027399313)) (lf 16577880275)) (node (node (lf 117110136283283) (lf 7084324422609508073488) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564843) (lf 11812429872) (lf 1564843) (lf 1564843)) (node (lf 1549291054346977352) (lf 129752439291926) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 9445881521099733975230)) (node (node (lf 125906229502117) (lf 116561655005256) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 882802294390292528) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 17181573200) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391803))) (node (node (node (lf 40133315338247) (lf 3539327) (lf 40133315338247) (lf 40133315338247)) (node (lf 61026184060943) (lf 698139315229851656) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925323) (lf 78074452492296) (lf 1925323) (lf 1925323)) (node (lf 69826438324271) (lf 8560181064089500958776) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1187857) (lf 783720904101576748) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 1130522263255973902) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 6124985642184786214924) (lf 64327135043605) (lf 64327135043605)) (lf 2023543)) (node (node (lf 963857191810515078) (lf 9371846788543219826704) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074909) (lf 15570526312) (lf 4094074909) (lf 4094074909)) (node (lf 2056413) (lf 134151425392676) (lf 2056413) (lf 2056413)) (lf 3227907)) (node (node (lf 2617548809) (lf 7895981168451274506268) (lf 2617548809) (lf 2617548809)) (node (lf 12027736550504451858498) (lf 882806692436803640) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892515) (lf 17181868148) (lf 1892515) (lf 1892515)) (lf 3162439))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 3825524745) (lf 7896017197248293535772) (lf 3825524745) (lf 3825524745)) (node (lf 14430052551) (lf 1130531062167699512) (lf 14430052551) (lf 14430052551)) (node (lf 1990819) (lf 7969741127546529169444) (lf 1990819) (lf 1990819))) (node (node (lf 79174032212100) (lf 878296495001272336) (lf 79174032212100) (lf 79174032212100)) (node (lf 91276186993368266130636814) (lf 16845438984) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5033730061) (lf 91268592222216) (lf 5033730061) (lf 5033730061)) (node (lf 1958123) (lf 1153030369411907652) (lf 1958123) (lf 1958123))) (node (node (lf 44531361898505) (lf 900827139401121836) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025317) (lf 1098963530759962638) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 118756651761676) (lf 117112149942421) (lf 117112149942421)) (lf 8523800663)) (node (node (lf 1269787) (lf 95667980976156) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 16846274670) (lf 12953559221) (lf 12953559221)) (node (lf 1826971) (lf 114360350015526) (lf 1826971) (lf 1826971)) (lf 3326211))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 7084360459103108497438) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 1130533261996294212) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 9076843009546522525732) (lf 16443547813) (lf 16443547813))) (node (node (lf 1946263563) (lf 11677319203) (lf 1946263563) (lf 1946263563)) (node (lf 8781505959783715618958) (lf 1044920334828765192) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966988943) (lf 6494001586253917896712) (lf 14966988943) (lf 14966988943)) (node (lf 17248936169) (lf 1153051262549065832) (lf 17248936169) (lf 17248936169))) (node (node (lf 97316510998665) (lf 963886874261880867) (lf 97316510998665) (lf 97316510998665)) (node (lf 11437260579666500304918) (lf 1130531059751780372) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 65426780905495) (lf 107761669537806) (lf 65426780905495) (lf 65426780905495)) (lf 17248985305)) (node (node (lf 990895282651873428) (lf 139648580960286) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341871) (lf 1062939682415673380) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 135251742343216) (lf 6376054815) (lf 6376054815)) (lf 3522833))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 7379562415175108132908) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119310502125765) (lf 140754334302278) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 1153029267886997542) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907479523466) (lf 15033172035) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 106114751783057) (lf 747682759690207244) (lf 106114751783057) (lf 106114751783057)) (node (lf 5436416017) (lf 1153018270757289992) (lf 5436416017) (lf 5436416017)) (lf 1153052362330144976)) (node (node (lf 14161207443) (lf 7379400270195359711248) (lf 14161207443) (lf 14161207443)) (node (lf 516147) (lf 1044920335768289302) (lf 516147) (lf 516147)) (node (lf 8191327264458147414166) (lf 96766955749396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056427)) (node (node (lf 303139) (lf 105565196386356) (lf 303139) (lf 303139)) (node (lf 869299194305118384) (lf 1130531060959739942) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 193520556818520) (lf 114362497499206) (lf 193520556818520) (lf 193520556818520)) (lf 3326251))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488486564) (lf 9371846814931498893376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035209) (lf 1130534363923857512) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 8560181059691454447664) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938927759) (lf 878297595452440606) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864371) (lf 1098963530625744908) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309199059) (lf 8707800026287440527368) (lf 16309199059) (lf 16309199059)) (lf 7852679221)) (node (node (lf 810733704834072708) (lf 7084333429808762830864) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056371) (lf 13154607172) (lf 2056371) (lf 2056371)) (node (lf 14564384969) (lf 6494001593950499291158) (lf 14564384969) (lf 14564384969)) (lf 17249067201)) (node (node (lf 1368103) (lf 123159530176596) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 972874286937866288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843843) (lf 135254426697816) (lf 843843) (lf 843843)) (lf 3408193)))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 1106053) (lf 1106053)) (node (lf 3288637449) (lf 8265006121918684200988) (lf 3288637449) (lf 3288637449)) (node (lf 15503909063) (lf 1130538758749208632) (lf 15503909063) (lf 15503909063)) (node (lf 7047258181) (lf 8560081973902582349860) (lf 7047258181) (lf 7047258181))) (node (node (lf 109960827576454) (lf 900799095143686160) (lf 109960827576454) (lf 109960827576454)) (node (lf 105015240155303) (lf 1130494775062216712) (lf 105015240155303) (lf 105015240155303)) (node (lf 7315431437) (lf 108860778528776) (lf 7315431437) (lf 7315431437)) (node (lf 16040911023) (lf 1153035866970128452) (lf 16040911023) (lf 16040911023))) (node (node (lf 44533509398541) (lf 878307492130979886) (lf 44533509398541) (lf 44533509398541)) (node (lf 6936804533563976614036) (lf 738675560972320788) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 17181016076) (lf 134704470204565) (lf 134704470204565)) (lf 17114783959)) (node (node (lf 1302683) (lf 116558702215196) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 2097179) (lf 12685058205) (lf 12685058205)) (node (lf 2056395) (lf 130853024677926) (lf 2056395) (lf 2056395)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 7896107270340352737310) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 1107993268392067099) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 7231916401692590342182) (lf 7449944167) (lf 7449944167))) (node (node (lf 3020136461) (lf 12885450816) (lf 3020136461) (lf 3020136461)) (node (lf 35737416622125) (lf 1130534357481406472) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040681615) (lf 7969741112153366380552) (lf 16040681615) (lf 16040681615)) (lf 17248936113)) (node (node (lf 792713258540826760) (lf 85771570872336) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11437512784544570589206) (lf 1107970730417373204) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 119311441748167) (lf 129751902421006) (lf 119311441748167) (lf 119311441748167)) (lf 16443449529)) (node (node (lf 34636696838159) (lf 109962706092076) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114341567) (lf 792724804284579878) (lf 17114341567) (lf 17114341567)) (node (lf 17114603743) (lf 118759604551736) (lf 17114603743) (lf 17114603743)) (lf 3391773))) (node (node (node (lf 13221666949) (lf 3244399) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307602444) (lf 9371756733043346669614) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455614601) (lf 1071971070926241872) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 1153040263003439142) (lf 15503777959) (lf 15503777959))) (node (node (lf 25839664226311) (lf 17047249022) (lf 25839664226311) (lf 25839664226311)) (node (lf 12953460909) (lf 828747552983023628) (lf 12953460909) (lf 12953460909)) (node (lf 1712329) (lf 8560117987306438590472) (lf 1712329) (lf 1712329)) (lf 1153052362061512880)) (node (node (lf 46731190509587) (lf 6420178585559972954128) (lf 46731190509587) (lf 46731190509587)) (node (lf 11584834534455200006170) (lf 1107970730551590934) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9076798001593970114710) (lf 17181081620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 208914994790460)) (node (node (lf 1351843) (lf 123157382692916) (lf 1351843) (lf 1351843)) (node (lf 1153027620231119024) (lf 1130534359494672422) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141302345490649) (lf 17181491270) (lf 141302345490649) (lf 141302345490649)) (lf 3457325))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 9371900862525073948744) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560226109437932765320) (lf 140754334580840) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 893029) (lf 1153040263674527792) (lf 893029) (lf 893029))) (node (node (lf 10671480971) (lf 900827138461597726) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864341) (lf 10403037198) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309182611) (lf 8707908112678497615880) (lf 16309182611) (lf 16309182611)) (lf 16443662549)) (node (node (lf 954862087519248516) (lf 7084360451406527102992) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9224227824150015983770) (lf 16845946950) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1008925627905638600) (lf 101166076067876) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 2105537)) (node (node (lf 95668720124038) (lf 139653010145376) (lf 95668720124038) (lf 95668720124038)) (node (lf 125908377182341) (lf 1062946279485440048) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925349) (lf 17181769832) (lf 1925349) (lf 1925349)) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 7046733833) (lf 6420241643651337650206) (lf 7046733833) (lf 7046733833)) (node (lf 1646665) (lf 936856485035114564) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 7305793448880598712356) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 1143993478645571600) (lf 2885804043) (lf 2885804043)) (node (lf 96218744414351) (lf 1130504670667014152) (lf 96218744414351) (lf 96218744414351)) (node (lf 1495254454881517580) (lf 135249057988616) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 17114718443) (lf 8560226107782356140102) (lf 17114718443) (lf 17114718443))) (node (node (lf 10035389090457605750796) (lf 900825483422728227) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9002857884217955877012) (lf 792718756500865044) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 1153030365653811212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577896633)) (node (node (lf 10478020865789331144716) (lf 94568603549726) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 532543) (lf 792723704772952100) (lf 532543) (lf 532543)) (node (lf 15101304989) (lf 107763951239216) (lf 15101304989) (lf 15101304989)) (lf 3260681))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 15772016811) (lf 9371909846634584522782) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 1130517868967493702) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 1153018272770555942) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049483) (lf 14228414548) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416622097) (lf 140747891343368) (lf 35737416622097) (lf 35737416622097)) (node (lf 1071978771065159878) (lf 7231916385199915925512) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 15906709681)) (node (node (lf 936845489248256136) (lf 98965710602256) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 466997) (lf 16845553686) (lf 466997) (lf 466997)) (node (lf 135804250415303) (lf 6494001589552452780046) (lf 135804250415303) (lf 135804250415303)) (lf 15638143161)) (node (node (lf 10551960982613777399822) (lf 139649520484396) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1144019871287591070) (lf 882796796832153638) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14967038111) (lf 135252279214136) (lf 14967038111) (lf 14967038111)) (lf 3522845))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 130303739125925) (lf 9371810776238875213870) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013061) (lf 1130534362850115672) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908967) (lf 7674674293757002055728) (lf 1908967) (lf 1908967))) (node (node (lf 9961376916589078724614) (lf 783715955829489692) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1466419) (lf 936833944040112140) (lf 1466419) (lf 1466419)) (node (lf 1712273) (lf 8560172030501967134728) (lf 1712273) (lf 1712273)) (lf 7986896979)) (node (node (lf 10182981059645083369476) (lf 7822131135164449013776) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548443) (lf 16845668388) (lf 1548443) (lf 1548443)) (node (lf 53332287348809) (lf 96767089967126) (lf 53332287348809) (lf 53332287348809)) (lf 14093884494345342271550)) (node (node (lf 1351717) (lf 117660629778496) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 140754334040102) (lf 614467) (lf 614467)) (node (lf 141302345474257) (lf 130855843250256) (lf 141302345474257) (lf 141302345474257)) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060971) (lf 1130480481410842632) (lf 61026184060971) (lf 61026184060971)) (node (lf 1663051) (lf 1130537662861443182) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 9076843016143592292400) (lf 15906676909) (lf 15906676909))) (node (node (lf 11745222791) (lf 963877533244899358) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025196665124454420) (lf 882790748645785614) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327403610181) (lf 1153049057083326472) (lf 64327403610181) (lf 64327403610181)) (lf 16443416757)) (node (node (lf 118208171532435) (lf 7896071233846752313360) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575901) (lf 14496235547) (lf 4362575901) (lf 4362575901)) (node (lf 1827037) (lf 118758262374436) (lf 1827037) (lf 1827037)) (lf 3187075)) (node (node (lf 1035923583015338118) (lf 8264852999531353325596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670170696942895236) (lf 1130538758212337712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 135255903092846) (lf 1925351) (lf 1925351)) (lf 3260741)))) (node (node (node (node (lf 1597575) (lf 3293529) (lf 1597575) (lf 1597575)) (node (lf 7046897673) (lf 8264916051025648255006) (lf 7046897673) (lf 7046897673)) (node (lf 40136939708425) (lf 1130522266879852612) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 8560181053094384680996) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 13087522846) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 936833943771676680) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027415695) (lf 6789140484234552836104) (lf 14027415695) (lf 14027415695)) (node (lf 17114718383) (lf 1153040265150922822) (lf 17114718383) (lf 17114718383))) (node (node (lf 97316511015053) (lf 954873085252239432) (lf 97316511015053) (lf 97316511015053)) (node (lf 7986421783) (lf 1130511268542185492) (lf 7986421783) (lf 7986421783)) (node (lf 65426915254355) (lf 90169483231246) (lf 65426915254355) (lf 65426915254355)) (lf 16577798361)) (node (node (lf 121506572181645) (lf 109961766567966) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 882795697320525860) (lf 516143) (lf 516143)) (node (lf 6510338135) (lf 127555160834096) (lf 6510338135) (lf 6510338135)) (lf 3244303))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416805) (lf 8264925065921484406828) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745161) (lf 1130531063107223622) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 8707691956389057855526) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 14362001475) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477585) (lf 1130484879725854732) (lf 4362477585) (lf 4362477585)) (node (lf 1071978771065127054) (lf 8560081958509419560968) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 17248886993)) (node (node (lf 5570224147) (lf 117657408552976) (lf 5570224147) (lf 5570224147)) (node (lf 12886417588) (lf 882790749182656534) (lf 12886417588) (lf 12886417588)) (node (lf 118211661586583) (lf 8560081961807954444302) (lf 118211661586583) (lf 118211661586583)) (lf 1153056760108089528)) (node (node (lf 999886538786652302) (lf 116559910174766) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047702584) (lf 936839992360697894) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 118760409858116) (lf 1843297) (lf 1843297)) (lf 3473695))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577741) (lf 9371810779537410097204) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502109321) (lf 1130538760896692312) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908937) (lf 8781478938181588418608) (lf 1908937) (lf 1908937))) (node (node (lf 96216999387275) (lf 1144021518205829148) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308920467) (lf 1130531059214909452) (lf 16308920467) (lf 16308920467)) (node (lf 15101206673) (lf 8560181037701221892104) (lf 15101206673) (lf 15101206673)) (lf 16309182643)) (node (node (lf 99516339626117) (lf 7379472327789397770256) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564827) (lf 16845766704) (lf 1564827) (lf 1564827)) (node (lf 123709622509781) (lf 135249997512726) (lf 123709622509781) (lf 123709622509781)) (lf 9445881521099197104318)) (node (node (lf 810742502000967812) (lf 117661166649416) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663171) (lf 1130511270421233712) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942040) (lf 127557845188696) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3473723))) (node (node (node (lf 1140924421) (lf 9664225296) (lf 1140924421) (lf 1140924421)) (node (lf 25841409253391) (lf 1130484879457419272) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663115) (lf 6493893499862860808200) (lf 1663115) (lf 1663115)) (node (lf 69826438291503) (lf 8560262128882793775160) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9346855575561) (lf 878297596391964716) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 1044920335231418382) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308436063486623812) (lf 90169349013516) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 69826975260759)) (node (node (lf 117658348609682) (lf 7896161305839299887120) (lf 117658348609682) (lf 117658348609682)) (node (lf 499765) (lf 16846225512) (lf 499765) (lf 499765)) (node (lf 1810587) (lf 135250937036836) (lf 1810587) (lf 1810587)) (lf 3260675)) (node (node (lf 7046750245) (lf 8264916049926136627228) (lf 7046750245) (lf 7046750245)) (node (lf 12027664485213765386246) (lf 1130511270958104632) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990891) (lf 17181884534) (lf 1990891) (lf 1990891)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p28225 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f9e2c4854e9fcb074432681f09e2307447884f9b87a6183c7cd4fdd9dae0eea286c3d51fb9141e286850687cf0f4c1f34fe380ea3dba7f0c63108013f7e078802a9fbb148c2014fdb813a164a792c69f1e4914f62a0853c9fb312c42c94fd787ba01dc2a184149fab198441ec6830bd62134431883c9fa7013c1fa4fa3873a3cae2d08f2a897f3e8c25dc4bb0b0612fa42ec61709fa1bb2427c85d109d3e9e30d8fa69fa31da42d785e09f4f14247d347db90ea1f6c1a74fcf827a3f3627c803d02ad3f2e27d855a9def020c3cc87e3100e0ffe1ea83fe8a37074477b45178a2e15e428d4fc98a7e1bb27e3c04101190fde1ed83f69f8b10047e1c0d90f3e20027d8c5890b0615123fac7f510c601947d84fc187b6012c1fa4fbf84e21a0a7dec30305f60dba7ddc2911e4117f62fd85fd005514f629e85929f7318dc2004fb7808e030a7dac7090c113ece02d8fa48ff3218c41e85ea8a7f14fc3fc4f499e92020a7d8c7ff1ea93ebe1e9803507cd3e9e1ed8fa69f5b1ebc3dd4f499e921fd27d5c0350a993e9e0278fa69f53190c2854fa788ba0fda7d2c3d50c7214842014fa385263c827d0c3b50b7a0f423bbc8051f42195229ac7770fe514c629a85310b253e8641588489f3f3d1c422454d87a6185c27b83e68a97152c2c0854c9f3b13942a44f9b89f20f9a293c6390a4e100a7aec0470042026c7ae836e9f3301a40464f978c9601b420a479f90ba1e7a7cac013001e05ea1a9c469011d0c66387817e862b0c641a983149f27062c2d083a90ea63ae40da4f918b66101c2a24ef780f23bda7c7c4d31f1b16b42f04f038b721a443ac418387663c0a0bfc183003605fa7c5cf8b1f1a35e41098db09f1b085c10f8d6e9f173254645821519093e260e7804903bd3e1e1cd85a31e5d3e160a081669f0713642b6876d0bc53e060568f370ce6092c43687cf90ae1f3a283c5070b253dfe04c80c09efb03bc0154d19815a34620fbc3b103ed3dee0a0817c9ef3161425c41c1831e3cec0e04f778eee21127bac09901f53dce2d985929ee302640624ed5831e3b542c94f6982b63da27b7c1d10c9a07da2f2c5770af612da0e0c5bb0381178e2f285770bc51f861a787f10fc13db61958f6b90f21f6642f87d887f30f6c31283f90b32143c0d34f698b32069a7b3c26704de08c406141c38762070a0d4c18d03513d9604c80c29ec7139c3704f6190b21ffa7afc84710b3218c42c4f5d85f6059a7adc1d3046200aa7acc3ab078d1ff607281368eef1ddc3fe84009eaf00743044f558c7610061ea84009ea70f5403284029ea3013c0b44f4f83a219243044f4d8c9201ac0f94f4b80ce04d27a4c8630f2521ae3fe88610f210bae60682eb165913fe27f886b102b217c40a46dd8c121d1436e859290cf0e641de478990ce1e2441785c687fb0f541fe4f4790c21ff27a2cf451e8e362c0fc8d789e8f08441028d6a9e8b35b46cf81ff1b05022603480889e87019c03684b89e8324fc0ba89309e7f01e425c46db8e8a1b6c2c94f3d845e027c07d4f3b828205a2065c5bd076a1d7a063c0c70022032a79cc4c9022d3cbe79785c6903b0e6440e4f3787063cd6339874c9e670de42cf8f318b923cbe1e0852d906a20dc3f643d1831e07020ccc52d0f161ef20b7c1890b8e13ec0cc416b82d6004c0b743cf839e010c313830703c902461e88351079d023e048800f011d3cb6034808e8ef7013c1f94779801a1dec3bc4f2b8b923ca63aa8f2790e620b2792c3b30ec13c8e30d83f08f2f20643cb450b83a207d2282c5050a16164a790c1d10c8607ca14bc09f052e03ea78fc6f70e7920761bc83c08f031e0440e855a9e3b05040c047618e861d8278dc1d103dd3c661ed83f8960b0f6c0e780510055216e31083f0909718841fc478590c2212a29fc78510b5128624d84a10a7e164a581cb051606164a78bc62900a20fd2428c4f913b9028e0c980a285170a3c145836e9033214440e47b990321ee278ac4a509460a923c7c7c30b921e3c41c4f099e121ee2789c67b05493c4632681f49e1f07440fb4145828a05ea786c14102f53c2e07c82a49e1321d44164f0782c2056c0154f059b36348c2528d98838716ec0c780f903853c0e3a185b90d3e1d7a780c1d10c9e07da77fc38b07993bc60c68ef09dfb055c77dc7f70f5721443d54ef990c61fd277bc64f03e93bd63d7882e8f9721a43e54ef39d7e20ba40cc87510c91e2e3c588189de30e2c0d4481b8ab61fd4431881a9ddf1f5442f87b08eb71d0c3ad4eed8fea218c4234eeb8faa217c4354ee9845e0a823c6c78d10dd3b9e05286691dbd3b9643988649dc713a40154ee183a607541b74edf845e09aa76ec35505413b6e0ff8d7e9db33b2c1df4ed78fce1ebe43487ae9dab051c0e047d390d21f4a769c3df07c2164a768c4e30a593b3e117838d06dd3b360c481989d973afc3f34ec9835206941c7816c9d8f21f41de87ef8f1e1fba41dc777107617aa3e8c8750fa13b160a0802a9d87063c0e14ec189ca145275fc86910cd3af63f28ebb90ea1ee275cc87b0f8320dc3e0487390ea21ca75bc0a504d53ad643988750fc91ed61cc837703120abc1e080a90fda066c3c6c78d0f693ace08b8eb18f5e21a43d141a7831a069a757c18906ee0662756c18b0b460e6c0da43c3872e0f0a755c66706d2164a754c47d096d) (q (ReplayFast.packedGroup 6 0x199411c504d82820c140b6504b860e07921fbc05107ed14ce299852f0b25412612a836e8893186c2244fd9895a3f62823c61d208b0c140f2504390e21d3a70bce170f21410612c850b0bda079481fc2f905163c6a12cc2590602077a224c44907e940f6128836ea07318dc02d802f021a40e4200503b80aa3ee481cc86b010540de23480431f31208640a8820a06b189c0f250338aee1522818c38d1dbd40be0358fa8a04318740f14f7389ca3dca80fc4f907cd406637b85168807148c2108402a01f18a40f250018c52078a7ffc25b03c5200e28685230f031e044014fe9827a025401b8fe89ff301a40434fe987aa3fa42864fc3808a022a7bdc03d07a604f40068fce9ebb01ac0434eed8b661512755c06d08aa022a70fc04508c2022a70dc067010d38660a08fff1ef50a7614e8eaa8a1b018c28640018002347a6bec5c70f8e20ba6b9c0611f7209f47e14d7190ee1d522a6c5810b1212f225fc5870b2212e2000c0010a9a018425f84171aee11a422f8d791ae218c43078777080135160358f5c8a1f143c78c40018a9a0fec000806b097e15446a283e31f5211aa6a2cd45097e35c42308d789a8b153403084bf082e18c42008f47108a351425f84170c621954306901f1af935561fd84ba9a8b351410d8d6e9a8b18c403084011e8e21147cb8d7b1ada1aec6c0409b8cca026c11c454d8002146c6b940d79dda195202fc3ad0799000668f8d6b1aea017c70d80d7097e105c6a2846908c235b46b88d7700c23d5413c88010f3e036400087ff1df215341008d6f0e5a35f26a2cd45040a35e26a2c05f1ad9035e25f80d700be3d1209dc2051c45017e02f86c11b01035e22a8d7280bf347c6b58e1f204235d425f84171aaa01a44148e191ae60f547aa87ff10021e7c02f81c919fe025406b81ad02fa3dec09d900f1a893fce30686549aab35541928d7f0e3a36027cbc60b0ca9389e75a87549c3f01b46ba8e1f1052389a184c3090a21389e2458cfe9c3f12fc2258d709c2f3d1c7aa4d6382ba052225fce1f097e358c6aa4e058c2e0f9a6b1c9df02ea405c4cf44bf9ac601ac42b8e0500d6023401f808f097e04d2702cd6300d6215c6ba8ff31c2d1df63be80d89ac738147fc87371ac535960228d649ac735bc7028d631ad640648174e1b821235b2702d0011ac7387c6ba806d1f2e210c6b1808d008a38141928e27085e386a6b1cff31ac5404e036808c9ff335d47fc806d1086404a817c2011ad940b604e80c2a0570b6c0a45029807e022a813c06b011540960e8802aa00340046ba4d658c360fd23bec79f0ef9358e6b2842f1ac514d631885349e9b0a4c7a65023908a1952810cd6f041235e280fc7291b0140760368842a03716f40e250198d5612ea80bc5bb037d387e0348f990026060270ccd1f020633fa70bce191c3e10bc70b50158c8e1052702ce09085e3812809cd79087235da36cc7410db21cfa70cc42308323862808c62107e9403e01b8778a01b16042c484b8a01711fc0154f5f9ebe1bb2800cd79084635ca7fccd77084235ca7e9c0b300553e6e3b980909f0316c47614f5d89763b261498eab8c923c3a43ac9d310d31dbc04848638b760ed4761400d8f560032430c5bb1d85217e392809090af193c20a48438c821052420c3db1fa520fe0c98f5c83df01d40f74837831a3b2241ac3831f0120ae3a38eaa905300fc800482780ce3fe2293c3d50a4d06c60c581b0836f062c0db419b8312066a0cbc189032d06e60c581b8836b062c0da41b3831606ca201c3d5080510161ea84048fe310cc7cd47c38fe21f0a3dbc7f10f6d1e9e3f887a68fbb20dc3ee4811906e20d23f1c837102108b63f1822c8f0f1f8c3c347a18fc61e823ccc7e30f311e0e4158782903f20ac40f480590562012407c857101d202642b88088f8b215c3e247a590ae1e923eac85f0fa91f1e43487c68eff21a43bf480d90d220323efc8750fbd1f5e43a87d68f37218c3cd477590c21dd22f5c8430bd5209642085ea904720fc2f54575905215d2410c8250ae91f7e41085748fbb209c2ba47c7904615d21a7c7df069d1dfe3ee834e845b1f1c116400d8efe00323bec77d00191dd63ba800c8f071e0c00647878f0e00327dcc0611f713e5e1ee8f969f6710a47d941f783a207da7a6c1d11e993d8e3a28f629e071d0c7814f5580ca3d523bdc3db0ef5216e1ed885a90970f6c4254f2387b63c8a804c0750a150a5e0388296829306440a446e18e8a1b8211cc1d304711d663a187588ebb1d0c3ae475f8e861d7a0f8c1d103e1068e0c681a2834b06340d241ab831a06aa0f2c1cf03c907860e781e083c7073c0f143f387b60fca333c7470ccd10561ee841485c3075417044f187c213c20efc1cf03bd06fe0c781be838b063c0e241bd831e06f2803c3850e950fd61ed83f487e30f6c1f8500580ea3c42792c5b91e493f5e3258fd6a00701d47d44fbb80e23eea065c74301953c0603c8f009e2f0f6c78b41f3805617ec0f941ef83a205fc07381eea003049c0434fff81ba00aa137c06b03a20a440f9426984d20d541374ffd8af612f27fdc6950d953fe609080869f3700f47cd4ff7808a11aa7fac5770af612e27e0c6211f813fce022808c9fe301ac0fac1d10c9207d27f7c06b1e213fb607d82d51eea027c35d826c9eef18c47bb4feb80d602327f4c7790ffd) (ReplayFast.packedGroup 6 0x258256bc36903e6010c581804106ae09ac56b848f15852b5e1ab857f06ca1634108820d091e2b7455e8acf0e5a0d4c5738515062e291627e82f114892aae5558051008a2a22555ca9900862e7a429c80510a5221e4438aab15ae2a24897821d1e1e190c5d24ad79556221c897820f04223c3c3218aa695ab168c1a14aab958207cc443804515562aee2478b9e9557011410881f9091e30847908bb6910f064c0c88b0503e6010c4438a7504062b1c7878643043a2b72443c48f1532080c5db8f0f0c86087461041f386ae0da4135913518c60d5c1b4826b03220d7c0c98be503e60a9415081d100560f6c4438ad715562b5456e86bf15d52aae1ed88ff891e2d9a443cb03031a23541ed8ae1174e3094055848b110e3134091820f155507ce5818191032623fc55d8ae518e209ec5e481d103e52b9647f85910322161c0c9848d15e62b9462784b704f60f748128bbe95e716440c8858703262bcc0e8802b179b0f742604ae58326063c26b80fa957723fc0c88193031e2b84572827b04fa2b1c55d81d101f600ac1ed84d715ad2c0e581912d15c12c0e11e8241174d2bce579827d04f22f32579c5910b0e15fc2c68af304f62c0a5f2cbef17ca2b2a631cc6317de2b2c8948be5972e06440c9848d091e2f945ee83db005607442fa8baf07ea116c0fe8a90a2530d5c1b4826b2269318e1ab836904d644a46319139226a44ac3549136a26b06440c99134a2732b1c0fc82051586408456e51378322064c56b848d160a2efc0fc8d74a26b078c0e785f30055305e1cd83be95af2b5c246848915a52b5e56b848f182d44c68958461225f44bc0fc820f151944be5ca8203151144ae8958211040a2e52895cba503f22f12894c35706d209ac631819103262f24894802b039e44aa894c35706d209ac6318bc9225244ae0fc8ba698c706440c981d1005617cc8958ae118c6078c5d34c6387b630942458c4d04221aa4631512ba25644bc898913384222b72898c3db225e2b4c24486a915ad44be1ed848f091a305c10886a9184144ae2f983db225e123c0f18b9e95ab0d5c1b4826b15c2194c56586cb15aa44aa897c1e3158544ae5658205158d23fe0c8819311fe23f40154ad58322064c0e8802b07b62b4c8958ad5225b08fc561512b83a206440c9821d14ea010c01591298be6078a56ac3dd15aa10742678906a24f0c1c0f05125815e066a4b5c96b0ab225a230fc6210c3e1442891ced90e9944861cb8327077e1fa63ec87e88143166405080990b260d640d4501982ca406288fc17702f200aa88ec5a103121f1a11ac2350549446e8858ef50b8d446688591179dea172288ac5cb022e1e9e3d38838a2270aec888c0810235160e2c485830a910d0e0db824f9e12171a124c24f06860922887c8731d760ea487581b70cf603342604fe78b663f9c260456189ca16cc20385611f22151c886c6fd02e23e4a885c3810152066a745c5a10b4628b2672ce8b19ca107c74b510981ca104425d51078cf21b2a882c411005543f61ba82af21f90a9e38785b50eb90a8e153835d0545440e3b1870f1e0544063878f24a1ff424479b50fd844e092a87dc76921ef1a4c87b50f98fde15d287bc3b30ebd43d643c8752a1e73ad43a950f1844e0ac441a41b98b520ea438381b8a1df01c478d50ed8a3612ea875c3a90b521d52874c47f0145439e31181e2a12f052c84b5079870241e437587b710e24362872c0751e1906e60ba87571d7206e2789c0cd1e25091e3ed87c9048d438e2cb8f8ca1c30cf41e550df8c46078286ec7670305436e1d582c907994366339874ea1af165c7c750d589ae04da775c6eb1dd5434e3f390d19d7e3cda867c4d70d2a03ac25e50bb88fe42ea866c7831049432e33b86750c1143261ce8752a18f0cec4334f8f8eda3e3a862c76d2187134c2f1508f8ede423a860c37f0dd61d2a85ec0bb217942fe11782c301d61a7e34f83b3054942f605a802aa177038405143bd877a42e6765874c8fc71f8c2484f6b86563dac3a950b78eda1352775c37f1dd61d2a85ac7d90f7942ce32481f0a1631a4c1d982a100e20a92857c7f90ffd42b62d684d30bb9429e1c890a6a15721cc3aa50a983fa38d2853c59720e1429613582652147188c0f250a1870a427e334874ca0fb0e24160907ca13b13942a3509b89ae04e284cc40f0c11425e3718312a12b07a41945093817a068a26ac4d50bc53e3626a8f8ca11b165c846509190de20442e1508f867a0242846c7731f1d422e1d383a9144541de1d89076a1130ea43a98eb9036d421e052866904d53bae77582f4a10b0c5c841c36304cd42060b181a6a0ff1f7443d45df8b5615942ef507d87560f3283dc7070ea50ba63b89074849b0ba41265073a0e6124a83cc37b015e05540cb50758ad241d283bc0e71f0141d62ca85dea0e7203c3d947e38fc621ba838c0bd035141be0279010a0db01340ef506b8c3a078279cc0ad01a20ac40db8f3920d31e943df481b89f200f440d83e6a0cf1874832c04303c5407622a901ca0c7186c4204ec580de3b12702c4fd1c090a76038829ca0c31f6c3e4824aa0bf00c421a901ea0bb01240f1505b8c4e07821fbc62907ed411e02690469f0b16dc761430b809a0c2c0ef83911f0941660268627061a079282bc8170a51415602583f2a0a718a4828c0511e31413e3f383be8ccb))) (q (q (ReplayFast.packedGroup 6 0x27f45874a9f952a2a7c5534a8d80022edc35e8a8d001e3b245634ac380020d5c1b286bd15ea2c5c3118bb704ba01340f083130e562a345778b34951b2b0c5538a8d04122a5259ac5910d7a2c5c5db800f0b0e3f1258bcaf500022c5c54a8a9f0d6e2a9a58bcaf5162e1adc5874b1780021adc4fe4af58d7a000458b873715e92c5e5db8049110d2bd62c8858710ba2bbc7e285870b223cfc42e44bf831a064c25f4ac78b0e164457784bc90bb2bd45638aa68a7f14fc42e4af195fe085c5784b13968e085c59c4ad780022a12561cac315ad2c3e6028217173527f610f89fc95eb2bd45e281fd17492bd6105821717292b5e602820b17652b1e54681ff15112b0e10f820717892a7e10a821f151127f65538213174922de0c9818f052203ea25fc25f018111a6311826303c5000645b86b7097e2d64035800116ba07d42348ac6897f00045b0820103f612fa45bc00116c22df410a821b097f2d540298b5c88d3098c54f4309824212e2000c0010322063c59a806902f5014e0218bb68003000401f8886800300040298829110d07ce0c881931585014e0368001104e014c25f400180a62c5c5878af500a605c42c3858d011a021c0f9811d15ae27f422a84690a8e0c24589800103f222dc5f34ad78b2206442c3819303a22b5a587caf500a62c5c0468be503a22c3a58bc5910b0e3d0a4fed12b13f92c3e230913113fb2fac4fe8bae95eb014c2c885870c462edc0f182631e8607d2029c053025204b40fa806b0d6a318a029c5fd02e2161c2bf858d011e021c20b846508ce113c029806700d6151c184851316262c3c3118bb703c6098c57a8c21164a30f48998c5095eb0724319820515ea2b2c5f38be11fd22c5a587c58d0afe144c2c381710a8e2c3c5cf8ba122662e8c0ff8c50974330f40ff8ba0973f2e7c0ff8c20961f2c940ff8b0e976f09748734b138b1a15fc289858702e2151c5e08bbb176e2c4c899c52309f22792825c627209544be39b8312a25b0da41ab818d0326030c06391298092099a814c41f0801409609490289f8b3b2425e4d738ad611ca577c29100e23b245774c4da09607941828514989716a40db4aef8b22161c78084b6910f221c35d8b90910f221c6268aee97bb0e143a64bd597f2080c5ea4b859d7a0efa577c1f500e616442c384b703ea01c40338a850d6a313a560cbeb08562f82443cc4d18961af435a84cf1582135c0fa800f011e2a145be8437087e08745ee888717cd2b061b4835f054a2d745778ac1170a2df41028acf16b23c045b64c71886e10fc60e4c4b989a312a631cb5d16fa08145ac4c4f989e2ebc10e8bc4989f080c1058bea989b1a8c5c84c4b8b22161c25e4c2584322eca5dfc01d003e18f45df400d801a055a5f7c70f0a892c860fa8b5d158204040858aef00ce2a12561c5f3153317d401545fd8c42011422d83f483eb2a642fe804303ea2fbc5ae45fd83ea2d7410285fd0a162d620facb7d164207ce0f981f515852fbe1088b5495af00ac1ee84b895872fbc54c81f303a22d740c881931586312c56b83dd0056010c1088d7495872a640f981d10b2206442c381931586010c6124ac396ba2a640f98bef03a22f94561848b184208445cf4c2580562ff61ee84b6958744cc5614bef9f5207ca563cb55041a2d820f9cb5d03e62b1c89586b317212f960c8819307b601140154ba7928e02bc4af4ae58c0619e2563cb731582064c0c88b0509162d9a54fc04322692a660f98b5d15ca2e9c54c8a9f0d422b5a54fcadd154e312c0c881930916308458283e29533146c5638ba7153e29d45ae8191032644bc582848b15312efe30c83650b1a198c304872d0e421b82563cba716ba06440c98203225e2b1c5df8b0509162eda5e4c21918092e9e5728b7d16431ad40f94b038b22161c2604af39c0a3eac5904aeb841e08645cd4ae596ba08745424ae18bfe19e256bc5910b0e12da567c095020235ca55dc0611f8929160c8818d009a05a24fec1ff172d27ee1ed83dd08e106160c2851b0a8922de2a881910afe16340c98bdd06122c5c28984f9117622dc0154309832206342bf858d02d20c240b3496183b6099247fc05b00b22f8428d8bae910f188422b83f48bfb06440c985fc905717dc33c41f383e62d721a9c0ab13f507ce5c0835706d209ac0f98353150a20ac02288fe905729d4022804300822c0c561821115ba20ac3928aea90572af45618ad306ae15fc1b2858d15ce0c5c28c8a4486a72b040f98353043a123c610805107c7083c5d2435386a601ec897819103262c14101848f176d0d4e1a9863d0a150d4e0f98015002e0d5c1b4826b0b22161c1af857f0b1a20ac44382a106a6083c10e821907c60d942c68ac315ba2b3c30e86431e2225821f1c57f0b2207cc2c3858d10560da41af888705420d4c107821d04320f8c00a801706ae09ac4fe848f184127f64fe848f17f927f632183650b1a3c4455d861d12c3182489386e087c7005400b83650b1a01445d289fd17350d4e1b4835f110e0a842bf85870b22163441581f3002a005c1b2835312c20f8c5558211041a2a9c54a89fd8c86186c78886090e5a1b824b0c35314ea123c54c435386d20d7c44382a501d607cc0218b03008a0d5c1b4826b06be221c150818d0b0e163456b8aab15a608446108fef20060d4c6188b3f183a152429289fd0156) (ReplayFast.packedGroup 6 0x142a5e0c04701892c0e1c788c58352069c0238f708d4b0af41a4450f960619d433b8bc10d4a1af435d85b91e062e8c462850e9783133c3488bbf8cbe1d8c3674bbb8ec61e7a5d9c10d1a052ebe16e836e975b0f6c1ee846a974b03440db46f987d21be43154b2b96560c5a5d1c3df17f92c0e3b1865f0d222c0a5d0c8451e8e3ee25cfc38d05f240f25cdc04b1e312e5e0108180972b01ac78d4289869a0a2211cc09f04712e0617c836e8ec316f41da876096c3058c0d54b5d856e207255ec59915792c863398b2083071d8c0c14b4f872e3b625a5c7ef077d2d1e2d381b696273afc3a6434986f23cdc41a887106922c4a5a1c0491ffd2b6e1c78ada967f05d42d381b493fb1fbc15f89fc967301dc0154b3595ae078c0218474965f40c4052811b09863fea595c36304d92c96371874a964302b41254b1d8d0e1a343044b1790e22c4e3f7833907752c3e1c781a6961316cc25e4b07871a0b140ee822f04cd2c0e26786c68d1f101c2a546898d121a3c3044909874a3ce20abc5ad121100ee01d815688d310fc2344851886a2142050c18d01412bfe1bc912295f718941f84a818b322a02166c3ad0599201e2cf880695ef18bc7cb4af580b640a2579c5a921112bc621290388807018c2014aef807a407a116c1cb04592bb61c09124955716a45554a9f87462a7a386c5b90e191006036840095d710d47d54ae9807a3812573c38321b12b761c8907095b71664840452780c6149a56cc3ad1f0118de31b827d0cc21a0a546c5bb15190f8e31283e295af01448004ad388c2359242bc07910ad2b2e1d48ebb10e616a455581b50dfa05c42a44ac79fba4492561c3bf1dae4492560cf171f82099255ec1a7035202647834ab782c206aa559c5a910ca21c475d88730fde06dc875827d10392aae1d48752954f0e143d78ebf1d9a425c8034aa3870a3b3254fc5a520f52a561ba82bd07752a462d48ebb10e606d418f8752951b0ec407c81c4951316842e34a8182c61bdc28a4a7d8afa06aa53cc59f0b8d29d63498763019528ce56d8ad90b2506660cc81b493fb0ce41e14927836e41a408c490989a623fe25e857b0bb5003604a803700190b3616683cc91e716ec46ec0e91d8522de2e3885d9e4e1d4a403c5531da11d762de83b50eb91ea629685c88f3f1a44065479d871a420c188470d8d361c343ac47978f6e21c43a647658eca16bc3cac70f0eb11e460388f6e8ef30e140cd4775870a1866055819a8bd313244b945878de21822287c70d1f6912fe1da85bd01961d743458fb4868f05647ad432f876a406a196c32f068e0cb20abc4fb05e2055a234c60f01ae3eaa200c44f20490986311826103c50f8e027850e84bf11546b2424780d23c720e6cb6716f2106c5b64187803e3d5a092c93702aa24ba016cef30e9900065c0802d00022b5c6278187030a07d403c800115ae061c0c281f5189e01c40924187830e2fac10b8b96830f08741f1412595ae16442c384c10cc600041b2858d189e19240929009030e08741078c3d15fe2d1c5d283d500b60414311818503ea2b7400f800f005e02547a781e5060a0c1c59286e1027a3f9413880d90f3a1e7c3bc88010f2a17a48148083184206be20b8f16830f00045608be117d623fc10b8631172e10040c2880716422b2c3cc802f01050496092821f043a2f62092cbc917d500063508125030a07d40008a85035e061c0388079160506be39081af00022a1432181870e662f520d7c125030a07d40008a85035e1ccc5df8bd506d20d7c03882a503e106be30c8125030a07d400781e5003e000454281cf06d20d7c1b2858d030e01c40f882a50cc6182437886e0830f061c6128bae830f080c1038bd8830b01242344125800206145488a89000208340928a94830b06145cb8aeb0e662eb20c2c213041e2f643998bf8805b2e0435b802c824b1ccc55b403380a22eda016cb81158600040c8818f0066075c3118bb704ba0134007802d03c20b8c092818515562a9c5518a7d0c1e10cc80f87f70f563f3c0bd8a80830b2df41058b58824b2e04019862304ba078417189fd224e2b0c5db8051009a145c016800f0092075c15580010b0e16340c281251e22152412f81cd030e2bfc57d8aed160e2bdc63881af1f5507365a38b3f16122d0c5a78b4b0c1e417c27c86d31f91061e02a818718a2307456c8c5918e203fc7a48af2830f061c2928c6b18622cbc307905f035f3bec7e74187830e06340c784bf0396073448488dd11e60e040d78246897f1dd459784bf15d11dd602a8517031e1dd45928b2b163a2af46388fab09ee0f4c04a87fb146605cc3c34775897e2b745738ad318e23eac369853e897f015407f80951ef630846158c711f961e5c041425f8b0e16342a4802d15562a8c53e8a75150229e455983d31f9e13e409e809500ba14943d489270ee900ce0198ad6824b2bbc03881248067000442e8a8d04be003c0388af1006603f407f84bf15b900ce561800110ba06145898a8d18a2097c03c8c3d0a4610a45d2803300ae3bda12fcac3000221740c28b13151a2e940198c5100ae161c2c68f1118d6152412f88b70f22020c20b842910ae30f245bcf471f66146c61e425f80022174546818d01fa22dc57880ff15ba097c06341858322161c2c6818f00ea40140c24125824a22da546c21716a927f60008a8d153e)) (q (ReplayFast.packedGroup 6 0x26d27d5cfab2215460e1d7876b07910c861c1822705620c844328b249fbb3dec1224a1f81a23f741588a1ea0871edc821517d875a45f251cc3a5074e28e284fc3af213d444e26791129f9f1af47544c9b9952326c10a8cb09acb1b8c1108a3f1f9e1edc4388ae69a4b35946d88d250416322a8c0c58b0afa144a8bfc38722fb1dbc1e5517b8ed61d7a7ffc7ad074e3aec5d24fdd9ffe03447ee8a1f070a1ecc05482270f9e0912854cd65191636141058db09eeb0ad415d8a3e9c1f3b5c1df419989c6169c0cc4e019eea003c7b24c9d993a383c8548cbe993b327410582171c011a760ff8d84853f1a74285829e85ff0d8c17f8266a2f3331c71b81fd1c2145661c682f922b1327664e81ff194d45de78c905300960992583c38d03b62c1a8bac017005205a28b9c3ad079545c600c8f1aa2df02dc051516d843208741018e3c99570804655516b8dee3c62434c075202d08864348220a2d33df480b5167881212ea434c33d059e21a28b2c4eb0e161bc46275163a196458661286089d7307a46c94a65875216a475c90ea8a1f02042878a64a2bf15f4587515d883a336a8adc5790355456612b836ea2af0f440378ec2a2ab0e340af80bf0345454e4328873153d45466c18d23050a368a8a7c03f010d34fe8a68a9704362aa269dc5770af6130263fcc7f1a7e34ea8a6ca9317b6087c5f64d3f843e34fa8a5cbdb1762081c54951499e7a3dd41355147880e16cc25b5145843e367a67bccf719652ff62d98bfc94fb0e345cf825b060a29f289dc0672276021a8a1c067011644ee00880faa2473e547fc509f8ece0f2a7a1c4f10b253c2e2d383a9153e05d475c4e4396b62d8c1048b7e9c17382c10982071ad5382e64381fb190935966b28209040e32526b2cd8b043e321a5b0ce431966084c705422184422762597c06903012c1e01f82648fd70ebc1e5475ba1663f943ad43b980d6142a110c3b904411f161628319845e2cba111c677160d088615f8339063208841bc83c30fca1f9c3f588731d7e1e943e2822316c12cbe1d88f0a84470b14117838d153e27ac6b281dd03b6088c03d808113c2197c2b3913b1e32448a111c38d045e0b146b281d70446194c3a68669165d359684f826696c33594110455d8b322d82110c2bf06f20e5c19c83bb0fca1fac75d88730f8a3d0c110855ca28342cc8995023891a1d32656c7010e0a20ec811422181fa270c5d281e9153e26944f58e41011e27840408221195a32cc89fcfe521663c0478d90ef00ea3f9a656c735103e32b43628ca6a27b003c78d513b89ca2a022aecf43072e0afc1bc833907761f94439855c9c8316dc32f8567099e101c239846b008a021c03480f51c7f40342a3455d81fa270c54f81e913d6157404789e10102322a2aec4170cbe159c40f855d1c79207e7f28f011e3601d42a5455d9c5a390c71d86bb0d5e157471f8e41103e212457b4f43872e0afc1bc833907761fac3d280fd0a1e270c4f08f430102269426380d1023144ce78090ef097532b66568439195d33de65281ff19ed0c6615f8319073a0de489987e70f5e18644c9513981fa3e5c20b8081011e322a18ccd65063144ce1e0837713250c6607e89ef0ec62eec3488f031fca364c18c83330e4237bc899820b0d8e3264267808e86331d8c78183191ac23f946c9831d1b7144de1b18316a26b0de43a551338cd22efa898c7cf0f7d15ce2b987529e171a54785512b86ee0dd44ff512786b60b6c892cf7d1d851a3e0b8868e8ea30d343a85123899e11d22c3cfe90b0e0c52889c65f08e512fe0658685097d08de11b8c24a1fb131c8894bfd97fa151a236c40708d93ba6162822f1dd11d7e348875e8643034419050d986ee1862792c04b0a253ba634a90b107663c947888ee8a12f2d2c43e5089880e12ea24cc4c707ca126275cceb9036942060eb8314a0f71f9c1e0507183aa3082814c39d20513c4e8758f131895417e1bc901ba0360f0281ec38d03ba1bd4188432183163aec3e883210fb52e962d48ba4a07319ec365502990ca21c480fca911695406e3f387af0c314006033808a9fff27dc0688a029fd3077437a83149fbf01240624fdd943e442c4fb4fcf947e442c5014f7d81ea3df27e5c33902ea169c1dd8ebd03691d7e2dc875e869b0d3414083289f930e940db4fc581ee3f7a7dac19105b63b3a079c3851f563b32076c0f301d92d1e06883a5168d349669290ef1b093eae3c690069f0343f47bdc7cf0f653d5e0ed8f649e933dd40078f709e872eec4f74f3f84da1aec1324f39871a19dc0ee826c8b23166c2c941938326164425b84bd081603ea793c7ef10393bee0ac815f00553b4676b83c09d933af41e04e059d7a06da6b2c18313dd34b62b3868e9a3f0d2451f4c71857e36a2635c9eb02ea269262cc36306aa0c42076c0ed00552f361ef8bcc98a32fac1b183551879313e16e86e08a7f14fc5744c3d86220c4c02681e298631fbc615c2bf0781309623e866698430b6c0154321850e0c840d84c1d8cbe1b1a3cbc3830f2e442a3d1c80d0f4530163f387af22152efe1bc83972245143e4f7850f03061a4426782d5177d2ff62c484b697f3012418b4beb85422f141524be79a1207fc6804be59ba635d40ff8d8697c3348468f81ff1a592f060d38bc103512f6615b82bd147d2f560249020979301c47884bc580e2) (ReplayFast.packedGroup 6 0x286415d8952a3d70ae44a651e99926367410e8ddea3cf1f040db51e3a3c647961d08ad4a3c728648ef8952a3c343c44a948e39e6e238a8efc4c9015a0aec88a51dd89ae02f409c51db835600ac2bc81488687168c1cd8342a3b3162426051d785660ae44ad51d5856e0af44d445298b3e14a28e9c5430f96447a5cbc019172d474615a82ad12b9473e4d689bb21e224e28e6cf371359472e2cc8adca39315e437051c7a01e3eb459f41b1874a062c0d84c4b8dde312a8e2caed1dae287a8e1c0e910c5359e0f48d66a33b09ac02690a291bb0e143d78ebf0ef21d34052919c84ff16ec1d688dc83633aec3eb87db036209fc19351c19f1241b40d151bf8b3206a284ad19f212a182270dc01b1c3546f610b8c88a377340c64480ff1a4546ae04091aaa373010c043401b8042006c07d5095830e009407d44a9896612a4235432b87420caa144c289212946de2bc8f909d8f3b1c54f486786f20cd48608ecb10cd46d60ba8f6c956f16641c880bf156d3dd61d18f74924f03444934ba5874e2e928d9c5b71f3946c62d98aca8ea346b437d457390e615cc3a851af86f21d328d6c70b09d615128d5ccbd197e109c65c51a98e161c4486551a78b323dca8d2c273064d1b7632586dca347089c1bd877ea3430e2c02f4ed586fe1d3a3f4ced514710ca616c83971dde1fa419442f586fa0bd4807519f8046007407d519d8cd209a28cdcdb50fcd1b7e36f84ed05c144e616083ab071244e2179c2d905e53ff62bb8ffca12f0e7484b44ef89de1b828ccc71b2331448616c9120a3331c9c37051978c5e11a2890c33522410b7e3a282df06dd3b9e75d88731dcd3dd62d28f74a32b101c23951938da212a4364478da01e1e348604b4b870a21dc43e829916950bd60aa82f4a2ff45fc3f2518f9d7621cc11090eb019a463a8c8c15519f5463e33d82a8a31b190430450b586a23b0a14cc3852169092e14c824aa31715ac3a04f6d87461c1c7b68a9ea313188c8be5187845e3b7c1338049230b18740f2517f9d7608828bec04303c944e61178db510ee1eec77351279d762d1a85ac7af1d7e3b34821c2ef200d409e3798740a01f0df40aa8ecc9dd705547754f138fce3bbe1cb83be9b6b0e143d78ebf1b693b9e1d48f12967f0e8459f4db58ef23b9c3a645a780a2403a195c1750b4e0cac85a81b49b670b241d583c885eb3bbc17a4db18026006c0434c4b8de61822602c38520861de254ac023002a030a34ec69d1b612a461f083db0a2129260248047061d28ae0838c88907b0c4c02683108dcb006400780c48ce30e8c54887ac8cdb16a41d481b4878f0ea45484349807e409a110c3a9189502a605481c30152060c1e38db3180a088452491850cda0d24515466d95b60ccc05482710742276454a87e50fce21cc75f83831186231c4f389ef0e9a1d2c55590eb0ce219b43728705107930166d980a9044229240c18221136a0e0c4ec899313de30140894db3867a0f1a044cf9501110f1e11083c7149244946ca89b5015209c48928db90d5e1aec3608db51b6636c4336862f227221143c28682a24b0ce44ec43c781520e1c1d582c9078d43362038e3f8b6638fa524c2bf0576292284fc67b019a0a8a84cd0ed05452fe60238bf8a12f425c3aa42a183a60744150508189da05ea82ec47d1ee53dd638387569a3f21cc68f867b21d5347e1d0818b1d7621cc6258323019a1f6c11282a486470e8c2d48aab064606d25d7c745175d2f66023804906290a7e14f82a494ab325464381ff190920d66808d09041631ea332c57b08fe2f02125c09f0cc902a6125833d0151092e1108a55136a089c125883494ab2954110824b1a3d28fe2768592947316ec7699124943f0dd41e04a0f839e07541884a03897a12ec23e9098815302a4878918493ff3dc40d142d78dee166416b486190c2417418740a9844228fc054876f04960d2452a4861861e189c18947eb8dc61d023e5c47f09811ed62dd91268a1f0e3c0af83150092068a122c077030102a611080a9049603f4122424b97b2092c52a42d782c63b02054c0a9071e1fac16b43218622188c61e42d7a30a02a41c7917304423dd44e189ef134a0e0c1138a39174a1eec3e58b2084970adc1588a4883db3dec12540a983da02a45078a03044227fc1588348848b0b546d441ed870e45f40548a1f140502a605489c30f6a4612089c39d078102a60c483210442420452a8a49070a02a415882272216091416b909f06a2044c06680d110c228aa089c2b10f661e9407e917f0a1e044a0f5c1ed03d6433270dc06f02f509161c087ad0f92065c70d8244a13f0e04188831303ae052c84f4751873e21cc3eb87510fb545ee0ae8312a2570ebc8bd4ec18ac63b0284fcfdd032d42063b783871386287c1d683c905560c840c48385230a02a4113910b0f5a1ecc3e7824503ae0b5c1884e1b8296420250fc76f070e0c8411080fd07960d6c1888313187a07a40eb804d0bda196c50f81f11a4a386c69042d785ae0e7c3ed4b258cbe1d02190d09f064208845078bd92256280c1cc8a0f07821f9c75f8b24a2ff0e9c11382b10f5a1ecc3e887a50f9e0a1c08981fd0489427e19086e304423eac5248a3f06ee2f641cc83c11d96401a6b2c3ad1d8527de37a86f116390c8619083ad22fd0c861c3909f1aca28e48c286e31f560c844fb51858442)))) (q (q (q (ReplayFast.packedGroup 6 0x13c2ff826d85aa098614890a883830e3417f414387022b0a025c2610d8209b41628f011096012a04fc38d01de41c481e831302d213bc0e0404b84c209b41628f010096027c360840900e612c425683dd099e1d8c2df84750286064a0e0c1c102d20d74013916283271b048544143858a0e343b784cf0e3a1ca40a1919f1c063cf40c983b703ba47ea0a1c38d031e03bc83888b7062e07040b4814306c2164245bc1cf03ba094458284ef22c509b63b782610d820b54148884b009609843b782d5013e03e4148828d052a3dfc36084b1095a133c066876308ea20d456b8b7d15c216fc2cd92170b2624bc4a1893109c206242d08221231e1eec41687c709061722025c09f04c21b0435d8407096212b426785bf00960e3416281db0022063c45b87350e4e2f6462c826c916f47cc23a404b8ede098436082d50522012c425c7352151012e3b7809f04c20b5407c85bf0d7608dc148828d052a005436082ab080e102425884ad07ba133c3b1847500960fb4028859b16fa1824903883523e61bc490b83710e7a0ccc4a18931231e0ea43f283bb12710fe62d088b6813f098436086bb081201cc1ee84cf071e1dbc4258bb307f211d438d8727246e027c04c80ef01e230940d48e0305aa15e40ee8c4f21290fe63b786c107f20b141488ad719350fe61c783f914312ece26786c107ba01cc425876f0e521cd423a8a1901e20a54162828d15ae4784570cb7f16ae085c5434a19871e414c78c8fed0bea03bc77d87b5062d212e1c7815f09e2068c23a80490e6a1c9c18a44f1871e057c02581a288a338b45d94321a2da0c84102821b19510c868b68cb10402333a130c76f08a2102425884ad07ba133c06685bf0cbe1b2c334800109e2212c23a85510e6a1c6c3938a190642098428d8f44943307541ad836305ba1ed45f590cb14310c861908311062640f433a81cf02d213bc304484b899e197c2ffc84b0d9513c620384cf002617fc39a87271e8620f41ac838d0b36164c27885f115c13d0e009859b1e8517fe009865f08ea18842cd91f306b20e342ff8592a3e7004c2cd8f4300a2013c8f992318e520c5a8f9c013009e01442cd830f1e870d9c16e8f4288a301cc1ee80cd246247cc2a884510ede1cd4393923701de03c47808ca723cb47948fc5237871e41c41898311039e3bea8f9d231099e197c8f986caa46b0e3c0c6807307ba068c0d482fb0afa0dbc770809f1df548ce79e91faa46348c439a87270a1d48c60af838f099e197c36584751736068a911c379182d3f8e7f18544a3d71dd44f94a19818e488c50c8e3506f2340c6cd8c89021a47aa917cf17062906ce2d1878f036548b68f882bd132d48ae1578968977f2efc4b95229818e367c6818d9b191210f40868ba6a44f0fd400a8608a44b2924064522395aa0d0c1d289baa44319cc50e4d6385b6358a90fcd9f1b0608246ca4ae58bea2b92832c62320c92c4e2d181b716261eea415c5ed10553c9606481651e49487664982031b113d9e13482671ece0d8c52452199e2e4862902c3052409328e5158105021232421a0c5cb10721fbc41787af105a3aec066801120020d048fc8ca31b3e322410f83c28683168c0db834107360e94500861912cd25364a682b923d91a7634e8d6ea4372b5c90cc513061a144290bcbe5021a29528decd6d237a367a008c011001e03ea90ac269147644b22f4c5e9072e2c5a528d215057e0ad4528521592e60acc4b452138b721d841da8fd707a1484651d8ca69bc736746498dbf1b1237446f191e5086209ec511520f9cfe33341058e3a95332a6478c520d9bbe324c1058d8896fb2df45ac820b150942161c69084a41700540644a21871a095c0ed8a20973718845cd45ff8cf217fc278512d9b0635b40fe8c889a4f0ccc1df48539a5e349c2478cf88a6704140808c7a83eb126c2998411225a07d2340cda11b3e348c6d18d990c5e198403084270d02214c7f051f5871a09a4133822f1c0147ae7c3894f128a25341cc91c49c2b38548f591f51a0947de0ba824ea3eb03fc64851eb8206041c63d51d180da3c26021808a9c7b3c240da4e159a5233e40868c7c9c1337846e8848d1a0d28ae6918a2b1b35093e2d1824f03692e061808b809c073fb41c682d48a7f352c6f2853f1b7d328e4a989f3015647da64fcad7237211d264dcca31c06327c0ff82171935380e651821f0412326a64fcc9f0416380a651cca31c1207ec1098c9a9c1338f40fe8cce9947385470482071945388e71191d103fe085c65751d19942082c7034e239c4633ac0fe8e4c96570e34025804f165538d68fa91d09aaf369c6ab831f1b2938b67168d0502163242716c10f022231ea5d9cd9b17663222653d1eb1c5a38d410f8ca6a3d747ac65f8209196947ae10582071cb5478e8f182bf23d544de7b3826904ce011c89b5209a0a60c5a903c4ad0db947ae1a191eaa3af11ac31086789477475c51d52059e2e0c1c28b51e1871e0634610cee1144330841b74a1994324784510520384fa09e46c75201902217228e8ca1914420ac44a94a3ba3a228ec15d8966a3ff0f0c8ebc2bf23ad47f61bc83be962f0de458b9134a3f72ebc8b151f9a3f60afc8fc51fb929e0acc4a951f9856a28828fbc4c9222947d68fa8a17056e25328fac2af057a253a8f9c84b08e947c62d1839b23df172478481b6a3db) (ReplayFast.packedGroup 6 0x12c56d80ef01f21dbc37b87330e6a094426786c50d7248148f982691f6e4212128c0f921de012c56d876f0e6a1ccc38e86f701ea03bc2dd87631746094415586bb05aa13842f4c33309e60b8c9028e23112617a452a81c1087627fc4b4888f11162efc33581e90c26362c6568d90912737546eb8c911ba6376c6ec8613087e2bdc3698f5e89c30e3423a81b307d641c47b288b71e7e0c5c0ae8f5a84a343bc19986cb04a21384302d2051e891386365847503660fac8388f632196073c7a242519476481c64f91bc83671024328417d928624ec2d084c521fe24ca04fc26d1cfd012e04f804b03660b14360916c809706cc04f82c50d8a1b043b7804b0ec61ca439a90ef02fa0edc00880cd24860fcc5c491df16fa2e7a0bec1b3013e0b1439a87290d8a1b043b7804b21de361c87780ef01ea16ec5d1817d031e0ccc1558605039e076c12882f9060a3df490691fb099217040dd892f247225ac0a4818909c213b450c881d0fca12043ef4605962635da0bec38d22aa41c40be83171df60c366bb8893038313245f2417d831e29f40dd8ca8813f1dbc0d9804b0ec616fc5e4809f02fa288425386b9094a380c0e085510ade1c6c393879d03b60c3407b80f1247a48dc1f0802902f6153a186c0cd23c90706701838d23d2491407b80f1045e48f4133818d0c0a07041868b0f0afa0dbc14d90a88c0b455439e923707c2181401485fb0e2605ec2a34a21979205f43b7809f009603347018a210aa209b4648821d1ba528860be86cb0cd200040258bc90ede027c0d98e031ab648ec07b80f121523e2c69f829b0a1617ec510417d8ede027c5e481b300961afc38c87250d661cc443a879d03b605f491e8d5b819a4914921417d819a490c92280f701e248dc0148ba30b6605f49258ddb1b5a0c7c6ad524b89921314448409f979203e404f86bf22d9491e78790a8813f03e42dd8bc903662e8c04f916da1de42a204fc0f501de195c38c87250d661e740ed9237013d2f263b781b3009603343b183330e3a1ca43998735248e45b426184a70d7212945e4924b247a0d0470d924ca49703348f4924b01ee01bc926d1f90a9647c450c524b871a033479e8267060a2c3c2bc8545143247c4924c2bf126145b6365866910b6490c91c84c91bb637646eb8c911ba645b46de52478e6a1ccc3b7804b01f203d478d91e9160649165288559127a0ad44df51459e360ccc3658669240e2b0c52892390ab20afc4ea4d3f9a7e086410e8c069953073c12d9144976732a45d95049871a0be41828b0f034615f48244ca79df6069a190c321194d490e1368dd09aef324c6ef82171aed48f61c680f1045e40c413380490185487690e8d9c9d3b0ddc0cd4e91a47a3a4420f8e9ca483074c133523f883a337291ec42b086e3a0a8f6d0951c0625368f682bf1299044e1bc8112912722342ac88929b0f374c6c3820b192148ee0e78f8a90eb366c6448d9d1b2a10ec19c8874a4732efc916c5591279481e3348d9b1912367c6ce843d231e2efc7e08450a3c71dbc51d8f011b2a32241038d82a12b168c8f885c9105a20bc8878ebf1e6e292a136c4c904d927fe262897c84db13144aa834312e506ce3b780cd13fe09b426186c50d7e12949038e0323c6154484a91ed143206cc0b8854b0e222f14854520781f23fb651d8e0284db012c4ff876f240e09b43658e032472380c7c5818508a23fb2903c76f0c4a1b0439286b3240e48b42288fed247336b410c8c90a45b2f647b84fed9fda0ae449c52079b3636842448d9693ff1dbc02580cd0ec61c74399873513fe130c36284a5240e2f248f1909523da28640d981710a9542568f8922d12612f261998d9d16062f2484a520781f247ce51d90ef16053dfe2ab893e960732246cf820b1b0527fe39a87330e521c743b7804b1efe27fc16a8295051a0a44581920d16fa47cc8fdc3f717122e028f9c0c7106a2f948cbc4c914aa2e9e21d8ba697132e1c5bf8a8716d2465c5c44b03831a2c0c2be8b8123bf388c5f28b1394aa10ec264893a93ff033436586691056439c07b8b13071e2c0c8ed8f0d1f2a27fa589c0c708a224bc498838516260e6c49c51db8af215dc2f285490829463e6448da31b4e36946cf8d9722db18d423450e7802228ec87391bc9eff1ccc3b7804b0b7603e407780f517460b5451d90ef0d963dfc572838f1df6068c0c28c9ca28b0e3c77d907123b517a626285e89e5f1684797511590563c3a84aca1907861fb440885c90b42167c4a191ab14e1420632b865b0e4a1acc61e81d506c645827f6c4c512bd3c1657687b710e23cda1a9c0c71a0632246cf8f0506a610ac5d343538b9620cc3d291150232477c04083529eff48a47918f43818e11446818d971b3632242188ba69cff36b46e9821f192138b615f8e039b2a451464446259e2e0fc43bd86250629351e6a38219043633aa6a3cccd043a39fa667ccbb040e38c25e4c5b300e22f2489f85450a9603e48404ca9840608747264bb3995e08146754b2b9a8e32244288d9689e313c41f94ac39b3a36241028dde943327542a989d68b230e7458b42ff81f23c02025c4cf0096444c32f87350e4e11bc17f85910d7617fc8298f190bda2f1464d484b8b420e741bc8f2e8bff01445954591871a1b2c310917720a6316217fc04b099e197c23791130e4e1cd43b78ad7062a)) (q (ReplayFast.packedGroup 6 0xc8265dc8b70e6a1cc415485630dee012c2dd80f910ae314465484bd0d8a0c82656c245037932a62c4857b167131465d18077202d2f2665b841d19712ce69178518916f03e415485bb00961bdc59c86a70d5a2f2478f8a731fea403445b4a738b7629ca5e4cb390d5e1a3434a86a705521dbc07c81f11476481464e4b3985521bdc3b780f90b76012c27386c50d7e2ce478f8a73098216242bd88b7a43222da59cc6f70b761c749028b35098216245df854503862e8c80b8a3b00ea327259ad2050a360a8c4b54a818bda1052273c5bb179a1bdc25e84bb0b1215ec23f8bbf0a2205940ae8841202e17d459c40f9855216ec02584cf0ede1bdc32f856b08e6101c2058ba3177e12f435186af099e16ec37b856b0cbe11cc203840b17462efc25e869508ea0fa44fd8b35216603e437b838f15020c5c27381d516392efe2c4857b0a292e8e0ae8181202d0aa602585bb05521a8c35c84bd08fa12ec35d86b31aca19e484c851b0c4625aa154c04b0b762e8c1544a739fae06fa538c94309923ccc538855914e52e8e6b281c305a92e268298b890de21bd430480151e312e262dd88b69493480443d485d90ba1722154ca4905521afc3b781c31fd92a368d585590aae25fa53ec113143129263b782a9009629f45248a8d1ff6223a546c5bb216a2a32589c47f09712bce6678e5694930aa402585bb071e2924546c65b0e4a1a9c61e8bcd05ba420253ec2a90cbe29263658ffb13ff42cc19048b79d8617061ad8351062113c616e8b1c855316ec0258d6503860b5402585bb1aca070c15486a7068328ec8598b0285530aa402585bb1aca070c1998763018e1ccc39a86cb1476130c2678d231912340c6ce80ff116d0aa62dd818f00960e3c3b7872906821abc36282d5179a12f425d8a8d076215ec2c7847f0a3601dc1548ee11df60d8c18b8fdf03550d0639a871d0e661ca43b7838f066616ec0258763038613c433d86ad21660d042dd8ec306b6405c23984751c82102c56b8f1d062d13c651d838f0d96199426784c109e2146c8c78a38868328ec51c85c119760d0445b45c18b8213248e789ff23fe0e74713496b9476327245bd1cf12d60e6445b4a39997a39b41058e32916f28ec8e7837923fe3cc43f385a11d7e3cdc4b14341810226bc87889bc8043008400980c4833f0b747b1404b8682012c357819f15b612cc35686a71ae60a7419086f70d461abc39a87e9a40a28820cfc76f00961abc0cf88b6896b11cc237872720a61e72257c1cf2481067e1a0804b096a1abc25984af0d2a1ab435187630e521cd414e9113033e1fa400d801102d228e484247e98b7e1fa251cc3f714711fa60c78a491442166c1ae836b03a6076c3f4419f819a06340cf83b724864124922912c833f13c41c6819f06ba099c1828a39947236fc6e884891bc128e69228b2a833f45540c6838d2092099c134908506d6074c0ac819f147129261c682671eae09aa510c38d226d22de353882a9117414c7c5482b853a0c821a0c04b0d5e1a54353876f053a098651d8b0281f3031c90a409f993a2e045f68a9304162ec2025c04b04c2027c36286b901f22b6c91e42519a7e453207cc261013e1b1412886bf0d720e3407c914900e20c82136c79d1e2e145a04fc04b04c203e412880cd0ede1bdc1368adb06821acc445809f1055222e5ec8f649057012c128826104da03e456d83410d663c7c37e82c5019a1d8c228888a86830b1491e426d8ede012c07c825115b620ac35986bb04da3c7c3c8832084db03342a8856b04da0d02415c04b04a203e43b7882b0d82033445b809f8aa215ac04f48b7819a3c7c3c88d2490570984025876f01f2094456d8011071a033436591490cbe1c64398801900de01cc5fe8d5714a2030c92184511efd1ed61ee84a78b0a163c25b426181f20944066876304c2130c36284a70d7e129424f876f23d9098612887b510561b04130482b809609443da80f70dee28847fd882b116e142c3118f4494431bdc32b865b116f31441ad835118791ed63b782d5009603e43b78adb00221ed435990e69117250c57989308f6b1b2c32f865b07ea0d4e51d8f4285ff0e1c7ac40f984a2012c2dd80f901ea1bdc17f83530bf62e8c35f924686a70e341a98311062a07540b287b486a70e3407a80ef039e076c7be907122f50bfe025876f01f2094417f84c3099e1b1435f8adb019a28ec445855106a5222e78f8791243d0bfe025876f01ea03e417f82d50ede2b6c445888f947648a2445c76f0cae28ec7878f431e2e44b217fc04b04a21dbc07c865f0ad611cc16a80f905fe48422aec38f0ab9220e0e781d31e7d13a606181db21062922128c76f00961d8c1288adb019a1ccc39a84e90986133c36284a70d72129424f920523ea42544a691bc89d309443b1888b00961ccc39a86bb09d20b141db90ef233e0e34155871d0dee17a4889847513f606cc1f48b7d00e648ca274c2d505222b6c063920d1b0e13a49029197106913a656d80c701ee13a464f8835242e2214057888291171cd4399804b04a22b6c365888b071a223c9028f45052e43bc79f8ac101e24064061488f871a1cd4399871d0dee444c23a89fb07d601cc2048f651e7a3cfc0e782f91ec6432a445c7330d961cd4025825110562b945e290e70c0a13a6889847513f60fac2038fc502fe13862748d6284a3) (ReplayFast.packedGroup 6 0x3572255c0090ede1ccc38e8729009612ac26184cf0d8a1ab435c84f10a3634ec8f4853f0e9348b449d453f8a360ccc29f86f1838e25342d185c9105e20e475f87ef244647320e3cda11b4e367c6448da51b4636646b6860b0da618d433083d51f66071c857453f860a2b5c587918f018e14cc42944f1854628ec4b58d9d15ae463a255c76f0e6612ac1a0c6950d5e0d02255c0090ede1ccc199804b0976146c0cf82ab0956139e6c384c9098a24ea25ac2e31c4637446ef8c931bca379c1828ad7087a1b4c29f44ab8976146c203840b193e388c6c38a1907861f9475d8245126209867a08eac848b29540838be0833f12ec28d909904c103e6802854481b728ac6518c7d022234a2004c04b0b7603e41c680090d461ab434686870d5e12bc0cf82450e6a1c9c38d85630f3a036c0ee900d0972313c1ef8608848b09140cf80090d5e03e41c686a3095e1ab435385bb009616fc39a84ab201a12e431283df0e4e1c6c65d8c4f163912ae357838d0d4612bc1ee89f70f3a077458e91650add09160cf856b033e002435786ad0d4e1a8c07c87350e4e1c6c25a879d03b607741c684af07ba102c1228b1d05fa13bc0b4802b1eb602dc1354245871a12bc3ce831303ba13c20cfc0090d5e03e435186ad0d4e012c0cf82450dee12ac78f879d14e63fd4806921889571bdc35786a3080b1fa49028b9a848b002435786950d4e27fc02580f90012067c357838d0d4612bc343868d0d5a1a9c2dd87290e3a091480684b91a46313c1ef8cbb0c1109161ee804b00121c7439480f9033e1abc1c686a3095e1a9c2dd8d2319762c7416e916509de09140df4347a48a1bc20cfc6af071a1a8c25786ad0d4e16ec0c7911308ea102c4fd84ab13ee067c3ce81dd163a1d1416e83130a0e0b6a0cfc6af071a1a8c25789f70e3a0b6c1f4819f16390b6e2ff838d20a6288413383472109058e90c8a38801303e41c685bb009616fc5e681630e4e1cc439a871b141e002435d86c5097a12ec2c48c4f05b60c642b18c5119510c66691856f061b32ec6ad42db8976459c2238cbb0465002607c838d02c61c9c39a8a0f0b76012c5e685bf061a002435c86770976356c06d856e8013012c2dd80f902c60c341c687270e6a283c38d8731179a1e740ee80090ac6036c26085891952313c5d1823310d2194206dcc5106260d6c16d8cac8013012c2dd80f902c60c3439387350f3a3c5c0ee873106320e34507871b0aa21dbc5e681ad0ec616fc20284c10b12313c119862d09ce1d2400480db04362f2206dccc9083a332a004ccbf19ea33cc6788c8119ae33bc66f827d0da6184c33083d300c218dc42688550ff21e8400480da8e931d2410e821f086e394a3a4c7490432398c20f8e668e9339ec20f8e7c89cf294465a8c7f09ce32fc6618cc1197218565d08af689cf087c7388e771cc639cc7338e750da60f4c30a866115ea1ffc3fc8911122e248c3a483991e5d10161c68a0f0b762f346ad856e861b0e343938735141e1cc45e684cf22ce12f436590cb0b120b748cc4163809603e42dd888302c61b0436282c509763c043b1876f0d760c342738625080a32ec1558bcd1936073c6ad86f0880b483c2028ceb041232ba202c21f040e3932186c4bb1e0216ec25e858909ce0aac5e687290e3a348c6278cbb080a1bc450181cf06191bc650c86f10ab2155c4f246f186f20e5c53885a11276132479844059c46096c7044163809603e444185bb179a0e345c48d25080a139c37b8f1f0d721e74257826d03b6058c761901706ba474c1358b9709d110165c480f9009616ec692831911061dbc5e6838d0c4a355c35c84af1976358c26085891aca0c847f2873d0de208cc3168cbd080a29442ac855714d20afc4bf4405951a31fc65a8d77197e330c6608cc519722bdc03085211f3e10126bbc21f1cee399c29089de996b396c72e8cb51cbe394c72a8d4795ee3e7c57a4cbd9a8e39b465e821f1cb135968b285450e2208ca6b1c0f9009616ec6928b89063234fa6add165081e08ca65dc6f51975355e18c84bb1a7f3c041904d25979a0e3435f86570cb61c6439286b3097a12bc2c48ccf989e08ca5c4c04b01f2220c3948b8909ce481435c8a211737058c8424b898e661c74394833301f20c6402588830ede16ec3b18b8909861ae46918ccf098216242a28b9b1e3601d40df4d238bfe0fca667c04b01f20c644418f01071a2e2435c84af09861ccc39483330ede16ec5e687631736459420782331977077431542338c1208cc8b14b9b8552491450c83c30fda20442e485a10b3e29741cc8a7097131ccc38e872901f20c6402588830ede16ec5e684bd09761b2c2c4847d1e0219dc6278b89039e182420991449713388c9228c9c910716ec5e6838d099e459c32f9113097a11d4203840b0b1211f423f888320a62e6c35d8b890e5217fc83883171e3a06fa5cdc6cb1766161a441c6f717462efa2c3c677071a2e6c8298f191106013c2c34bb38cee0e34394871d189e432c0e781d503a6220c18b917702c62a5259cca95110528e61c68f66916f1684798435399aa48fc67542a9976628e207cc04b055203e445b8cbb0d5a1a54357876f0dee1cd46678ff5201a2ce40b1850906a5333e2b185bb202a01dc0df4cbb916e03e415485bb00961bdc2b187310e6a32ec26084bb19521b145d1901700ea))) (q (q (ReplayFast.packedGroup 6 0x1dbc38d81c10aa2012c2df817d09763ff42a686cb01b60f745878c4f0cd205640b2856f0812432c33284bd0b3a076a0bec1630e4e1cd4004838f141e2b6c0e0855100961d8c2df84cf0d7215bc2d98bcd04ae06a40858d3b063205f212bc04b0b7e058c0048adb099e15bc35c87270e6a143c38d81c104ae15bc2d98bcd22ca0e3c507879d016e077418c923704663f9c03a865084af16cc1c786650de213020edc5c7105e3afc8d78256801307040ed86cb0cd2058c393871b0096153462784bb07ba002406d87350aa21d8c1308567081e05f41c68a0f2195098615483850e9a21bc40885c714f216844c041db82c61544004876f0986172c41786b9099e1c6c39a87270382012c3b182610b66158c5e6830d021605f41c684af1472077413581db1ab60d8c7f38f3b06250c362d98bcd152a031c5ec80c3147207746ad87ca84c31ebc13082a902fa1ebc3bc80a5071a09ac1b18aa684c3042c052877904c10bee553877906c63ada154c94912963c2c4a242619c5a28445068f0b13e5095e79b895c84a7215c25d424581a23f220e0c73102c505961ee8b090822402a0b1c76f02ca058c16286af00961b1425d8f010d8207048544163838205940b186a7071a1a8c25786950d5a012c06d824504a616047fa87490a7e1bdc8b2879d1522077458e42538d2a34fa122cc931ba2377c6ce82a9087a3c048898a5082c705941c682450d7212bc267804b038e070465e81630e9214fc56d8f1f0b6645943888a39179a07741194163997a042c1298d3b0682095c56d816284af0e342578625197612ac7168a1884a70e3425783dd04a62b6c78f8a3909d2192c0ee80191ab61052129c3dd071a12bc312830d0fd109163b1804b001205940e081c70d96094c25d80db048a32f2129c6cb0cd200042a68ffd071a1bdc28a8511141e41bc12b9099076d09160b2867507ba07043a484090b0e11d20e3c38d0d7e1acc299854d095e0f74320865b0e321c9466741c18ec600240b281c7059e0b1402586af0d8a3ff416d825309763c042a686c10d760aac1c687290e3a0edc62782fb038209142f4874883830b3c35786c509760f7436082ab0812101c23a8245128607041f48b39046507060e0893114fa1f9475d8260848b12ec1628f011c2a096c1228be485f72de45cf8e2284a70e340c681a9161e094c17d83b706dd0b6e2c2858f0979071e02581c70d5a036c16d900d0d1a1a5429985810e3a07c41548eed0a7d071e3b78165071a0b6c02584bb0d7212bc2998581038e1ca4510840503ba0c1478b84ab23d22cac29f82bf14310b6e3b7804b05b61ab406d86950d461ccc0b283470e523c0415484050e910d1e16d86ad001205941c686a3095e1a5439983dd0ec6102c23a87290e3a17fc78083b71e8a318c0ee82f9163a2ebc2778f5a85b70b6c39983dd038e05941c6804b0ec61dbc394851b0546139c35c8a21095e10140ee8d5b068e0aa2273c0db158618143a442db8e660f740b2804b099e102423a854d17661b2a0e3c04b15b60b6c2c0853309e200243b7871d0e52012c16d853315b605942c08763097634ec1a084e70d722c3c87291e9060a0f8c3a48a19057e071a299c6bf0a65160626784730a671a9c25d42db82ca2b6c004804b0ec61dbc39987290e3a146c16d84e709e31ab406d874923d1139e56d915507e6063415183b72092388c922918e85b70f7456d84cf0816139c23a86a305b5139e1ee915515b60e34267840b1ffa06a458780b71df617d42578f190d6611d2255c3410b662f346b243e38b66151a12bc4bb07ba0e348b3847521960b745d78257061e0f8c62c43418b02476215ece3d0b910a963278608838325d42a989768213168c3d687af1d7620bc0db81090b91067e0ea81c082cb067c025876f02ca1a9c35686950d5e0a9415e8adb111d0af61a09112854b036c2738749192637446ef8d9d087a257c915897282cb067c02582bd15b60a940b284cf0d8a031c8f4810b0a7e13943788d3b24323e2a0b2c19f057a0a9437b804b09763ff42a684ab09e214540ae81650a220f7456d9219018e0fd462c8e150bea43a4882853e89e3012c25d819f054a0d062058c9f1f150a9615e86f7033e012c35f86c109763ff42a6921b18b2170415291e2857b1dbc0cf804b0ec60d0426184cf0d8a1ae435f862509e21d2415e80c7021746ec2998c7d021633e215ec62509e21d241c786650de213042ce85b30b922864416882f10e63afc89a86e30e7a1bf48648681057a26da378c51b215113c66498d2b1bbe36746f08dbf020a10dc339895e8683067c02583410de213c42558749018e38523f4c857215113c6378804b09760f742a6876f033e1b04278887506a20d541528a3a8de3067c32f84e7911611d2255cc931b5e087c6ef4341833e012c2a684bb07ba0e3c278876309560d0432784e689e31c643928c4f210112ae7fe838f03522c3c02384bb22ce197c23a84071e320f8c2f887130e790d067fe81a9097619943728b09082907061b182dd22c1067e3b78733068200243b784ab0e661c7439483330096067c26184cf0d8a1ae49028b350de247a20cfc4ab09e600243b787330e3a1ca402582e30976067c28d86bb096a224c27881c08a7f3dfc49d41c195b648140638a5503822e9c41a44f18a362b6c203817f018e385441a848d1e82) (ReplayFast.packedGroup 6 0x5400b865b082e11d438f8719033e14fc0218349203a146c3858541163a280c1008121011d080620a849b0402105c2168368893739ac1068d748693105474d8e87085a3a7a0cfc4e708ea1c7c38c86c309de010c1a4851b033e0834287434989ce13bc01f86c30d6a010c134871f002a005c23a871909360d240cf450f9cde39a420d8e648937196c31f86a90d861ad423a87210e324074252870b0546135c24d86090cce0d741aa83c9147638dc0fd8e1089df1b0c23a871f0e3213c42ad44e78cb61c6438f84ef09ce14fc36184750a1e156e2ad85810a36080421a8e4f040639ba100ce47040239922c0ce87086a3a7a2adc6c308ea1c646708cc70402146c659453f8a7e3364676842d19d114fe29f843b086a3a3a29fce9308623a8a287c41707ea13c62788ced083e3a4a278c41b08523362277c71f0e32139c2778de90836371220ac4151d261064751441587f6108420a419f833e38921a4c1fb041a0d2471944ef89ce1c7c38c84f11b9e100427744f189ce1c7c38c84f11d0e3a7c68b842d082a1ad42478ea089e33aac26b84e70e3e1c64277cde91b8a10b46ee44e78cb6105c1fa44b584b62b5a258c5230ab512be12d8bd4895718ec7a944758e321c846dc44159d1e106c74d440b9ade36140fe8c8a880b154c53c43c3873a1694879811286d33a7c7eb851b1ad20c7472743658b4229248644357825a022a1a4ce490836391a181c38b237d0b7e2c4857b0a210b3680084c084af168442e419f9c42106c70e41938b2e06aa0b4caa31f5a06d20b2d17f0785050e2d08379073a1724416882f107221cc75f87ef21921d2c1df86fd0dc60ccc39e409b80e23c82004c1430ec600240b4838f09ae0ccc04d82ab05a20f1436082cb0d5e1cd4899819f017202cc08f8adb1ffa12ec0d383dd060a05640b285bb037e01dc2028ca71c4609841e18be50fce131475f890506f23cd20b2c38f1ffa069c0ac830509760f7416d8adb22660ccc0c683b71dc23ef46538165044a102c0c9419f871e04c40d480e90bca0edc91a41938096388c130839707860de43f287e71e623aec43984c50326062c3bf832313c5064e5188a9f145d026e00484d7028605a43b1876f0e661cd40c986952166105405e809b21aa03a425983b715b6067c23982572419064e0b487330e52002426b81430d96105405e80b901660614572813701ca064a12bc26104ae3272154c127069109b61c5917284c70e2416642378d3208da000c369000219a41ab826a84ab16a488741b380de38620cfc18d060a457c5c0419389d20e3c77d9071062d050e0a1800909ae1dbc168813902d21d8c0c980e901d60edc0cf86a7053a09520cfc7630012135c0b4876f02860b440c980eb01d20edc09c8733226609520c9c14309ce00220a1c00903260b2c36086bb0d5e0aac3b7816909ae1d8c394871d0e6a098c074811f22662df49068333028611cc8ca8475175a06cc25684b100962b5c41a8ae1033e0de41cb83c305523cc20cfca190df2141c0cf83171ec60d5461286091232247478588ea8287483419982e3028613cc9028893106a09b41bc83c305531f9c75f902284db262c52a843b015e291a131c00909ae064c35782cb226605a43b787350e3a1ca436082ab0ec63ff42a682db026209b41db84b5014a0ccc1548143232a28641cb81db04c50aa628a8f25060620fa136c4d70b7623cc25e835b06a211fc5fc80c884c72bfc3398984828709841bc8397028615644c78ac71361050e4d78143131909864e9855913a9095e15982b91351076e1bb81da832705a400484d7026e03ac877873301c204e40c98f4484ab3d146318b0304aa2e04543821d16fd064e02480c882d3064c00482d109ae1ff4004819305a205a4353868d0d2a09820e3c0e9026d05a6004819305a247740c9800909ae0b443b78139016a02ec3b1838d04c61acc39881c70cb61c6439286570cbe12bc07480eb01ca1e747878255243a30940b4826d06260d6c1b28367028a41c41548bfd04ad05a612a80b50176135c1c683b71e1a476c255816922ea291416f823284c7064c00484d705a204e436582631f15139e16890d4887b0e64559419383261abc353800909ae20ac09b43158b423ca42e34193862a1b048548009062a064c16590ee8327002418a82cb09ae12ec7808192862b002426b813701c2039409c831507ba10f41c780b9246e41c439286cb09ce218221ec00909ae04dc070813909de1acc21e44ef8d961c945ec80c8862b002426b81390976038407283150d661794572843d161e3bec274c5f30c0219e221ec0c900923e2a18ac43d2226002426b81390976038407280eb01d20334365865b0e4a3c845ec81e3062a3c345fe8bd901920fd456d923704ae378a273cae51df64892255d21907c23b8a21ec43d0d66002426b8139030a3e2a21ec00909ae1cc43654415a1360022202c9fb153211d21a3d0291e6d0c661bc8f86805b00b42e3425784ae24842a9891e861b24844928f0b11dd0aa61ee8c21175e104c0c342619e1e0c8212bc5570ab224a20edce0f033507060e08e39040633220e0c2191955058e65b8e2f040e394a025c5a10b46167c51b40098096002435786c502c612ec39a86c10de1002600486a702c61cd434a89fe82fb16842d189588013058c393873500120e3c507850f15b6)) (q (ReplayFast.packedGroup 6 0x2f44096820517e90c1603c87ff100a3be44248aef165a0c14606820904362f445fa86bd1e9a31cc57b8c76860b20fc18286650c460fdc83640658c2a0c9403285350e3a15045fd820517ad150603c863104de14343ff8ef90aa2162c2be8511025a1994426453584de01e4318850d100a21242c583fb0b0a15440b885470e8a1d0c38986450a6a08241028c0b17b62bdc35e8c088a6b199c5dc40658c2a09bc2a8858b0afa14440328b5b04122d8a032c04304de01e42a085fd167601941028b3d025a199458585350fe117f602180691ff21344046454196822ee47fc8205025a2f7a192c61504de15442c5857d0a220c942a084f709f62d0458f86750bf9150630a832504de15442c5857d0a22010c29b882b0a4216141fd85510b1615143fa854090572d445e98ff9040a04b45fb47f58aa201a459d8205167a1b1439c432584de18c403c83250ccf13dc401432598660c945dc461584de15442c5857d0a2201ac7f786150cce13dc27d8c33163e0c7c1dc8bff0bda20fa333c5230b0a0fec2a8858b0a8a150602180790a8118562c283fb04de15442c5857d0a223fbc2a2806b008601e41b58361053e2d445a0852109ee150653684dd010d0a7e0358ff9024604b414f8b948a330a445ca414997fe309c10d814884df01e428c8667105615046018c5f043e082410d8aa517862fa432686bd1e9a09bc62a8c570c2a2bf22a0c82b0cce14645c9871b181e087c104821b156a2f4c2328541025a2d7a333c519171a1c8c33347e98ab618c43bb46678a32199c62f46f18fea2ba2333c71d18c1199602183051b6205b228cc53707f621d428c866518a621a423846658a3221d431c853707aa01e439784650de21fa45548ab10c1e195442388451df23d1c333852714fe2a0c41f867509e619923f4c8750de214dc3f4873518dd1fa602d863900f2183c7bb88928de31cd461a451990ea1bc45b4872f0c7214dc03c888b10a620ec307851909e619d43f48ab1112621147a3888e912701e432a488f8c722bd23f4c60f0c7213f432a88451e8e2bd453f4519907614dc44588530e5e18e41ea80790afa162c332883f0a32277206bcab114fe035c574466580f217b4311900900061fa455840038c1e1b4c32a88471df219941f38003155920ee29b888b10a61cbc31c83d500f215f42c58c691552185c369888f0fe6224c4ee8519107e17b4311900918ca2f1c0e4883b0cc2319c3568c6e912713cc27e8675164d223e30b807915d23ebc59384f30ce9222e5bf80790c72183c32a88451e8e149c59b46f18c7214dc03c8c53183e183c3788b450eee149a378cc1f0a6e314c43a8869154a163c2c2857d0b16082c10e8bc317d2402435e85ed18aa2d0c378487590ea2dea441c48f15bd21d641588750a6e183c31c80791116087c32a88451e8e149c441879d04a1222e60886b90d8a30245ed8251091e08142328ad1176a04a42a0488390a62cda43acbff186a14dc61186c504362f7a2fec5fd177121a60218c1f0c1e18e403c857d0b160f3c2888c5b0caa211c4228ef91e8e199c2938b23209a2d12430cbc7040e301a42ecaad0d7a2a4a429c04308ca3e62426cc79186a199c598483f809a411241acc09043e2ab2415c53716fd1ff635e8b828ff304b404747e984162f4229bc65f0a6d1f2e57587f31e8e2bd2378c48f146514de32b861d00f21d1c3a281cf116a18221fbc36b06b21bc203cc7cb0ff2169c20b83f70a6e01e43f48fa716de2a1c2148b7a8ff314dc03c8b6f150e107c5b447e986b215f41b3858b0dee44bc28a47cb8f962dfa302c605153a107454d47cb80f214dc5b7842b150d1bc6094812d04d517f61048bfe8a6f14dc033858500f2163c25c8079082e0dac1ac808f025204b45b786f1083a2da456b85fd04d51bc603c853700ce007c2c287470b1e1d140e78b7f0c3a182431e84c08a6f010c20b808c835f06bc29b8c3b0832312229bc42d083630da0d7cc151832108460f407980f206bc5b444138d32073c31482a5178e080c5f641498d7a2f7a03cc3dd0e8e1d140e780790c12104c0e787450e8e0f7403c86090c8e18b42c2857d0b1e0db436e82a50de210bc21984370c1e0f4c20b8149154a2a845478ab5155e129453d82850a6e072435e8aad0cc21a0c42687f90da62ac4104872f152d1e763628ab88df32a3c29bc205152505260e783dd06d60d9c2c5804323a2078c7cc8fc7029200ac85e90ba80f31bc42198437082e1be403b807900da2a0c5478aa5064a14dc55a46f98c461be40218049155a1c7e2478a768df3023454346f196fe1a660e7861d0ca114de3a287430c9614da152c7470e8a0f7415246818a420ff2001c66b00061fe233ac04d2099199e20e8ae88ccb183c21b8fae8ca31d1c3a283dd2319047e024825b023e3dc231fc209179514de29b87128c0b10ac21b8c148bff1c442a245e98ace15122c3c7470e8a073c1ed86290c11160661f8c23083e2aa22adc60f0c1a30b22a0c06b1e1114fe3b7833d1b65143e1c581a289e30c147c444ef94aa085c1058d6a83630e6c1b982d9077606c43f244e787120b3c1e6449b8736168c79844158fce1fb40b7c7af1d7e20440b7900686d316c41d683d0869301a47e3420189e21604670419f8c7e139c007850b0e3211d4273819f008a1c840288b61040e07ec652419f89ce) (ReplayFast.packedGroup 6 0xa7c34c84130066319214fc0030b0e310461f80330c862f8c1018bbc813f09bc001806504a2027c6208033043a2f8a04fc09f00063c5c223840120a509be001806504a218a40e78aad153a00cc14f409f80ca000c31481cf013e09bc54e829f8d32119a137c09f00ca000c137841317c60864600426f864a027e0328251000618a40e780331882302434c82a50c7e3192032c2cd07f6130c3a3800307b61d14314826f04a2000c2c3809f053e01945f88bed030a18f45668af117e501960018587013e0a7c184863d00c90c26128820317962f3c0c28af115910a7e1fd84c3053e2aa204fc6530006169c04f86f884a3130c00185870c52163c2c281cf04a20b34184845d15522a4c23384b70c920fda233ca9315520a941fb445d80062b5c334836b06b20b3413584c308ba000c028858f0b0a12e4033811d010d1176001840988963c5a184c00309860c242c342cd8986000c2c382cd06131a6414f42cd8006130c8298f170b1e161416684090ad60c242394409859a000c26190531e2e01442b5840108e63d74721436d8c8a129a166c00320a63c5c2d3862907b61d1c2c7836d0b0a15f40e786dd088e100478f425184a2000c261905308023c5c20485870c52073c22e86990c7a0b3222ec07b08e60a9443044098292194c128807b0986000c2c3840908e51006001862900a215f42c58c4c860f20fc28a425180f6130c001814908ba111c6b99052813f01ec1b5836d06c2094410e809e859b130c25341499e2e000a032c203178d000e032800302921a6460a82cd09123102166c0030d321acc623414980062dbc0a482cd060d0fde1028a8e859b073c1fb8c270c4611a415282cd17bd0fde032848b039e2e0c0c2862308d20a942384307829201946328c23030a122c56f42db85220b6a166c205177105265b4848900c9035e2298fc680cb000c5ba80d70cd201940a482cd187e308c554840111050b3634c8a9d08ce419c35483f7059a310a0a4c06516ea000c0a48c3f060e1ccc623430780063004361821917c5052634c8b7f00cb01945ba800316de128c5c3406596ea194c0a484b100ca09445ba814900ca12c43ce821f16c5019618384b10c5e035c33080790a4e211c4228ef90f0a2d7c03285370a6a2a6c558848f15d229dc2788a7e8a6f3efc780453580ca3be406b807904162ee45e8848f15d22b2458a84f184b613c2032c7450c4e4164032452781ae182c44944b1800612c45f186c5188d0b36021867b0b1e161416644b1823e2d7a0a4cb75060e0524183821d040a146c54743258ca60942183c00316dd035e00180d718821ae462340d7839e1a6406b8c650c461af41528bed178e080c5548149808601b4227808c81af1ff406b411f889e04b48e840d786d60d8406b8b5f040a2d6a06bcf151e01019639780d68007052403280030e8e1d140e78527023e187431e81870c12005c81086a106d60d64355826b09121aac5f88325053a2f2c1018aad023a453a08fc0650912122c08f8c65030a2b7a08fc11f060e149a08fc0650912122c03c846918ca2b8c5a1811f0c4e2c043f48304860f0c1c00183fb0b1e161425c829d08e214d45d8821d09622a3a29ac20b040a2a4c258c067096111c6566820515910c1e245806580060fec1838c2308e20194613447188e2149e1fd8003094d11c62388669060e308c30e874706d61d141ac81cf0c7a182400b81e30a4e1aac1354527860e308c30e87450e8e18f414e8bb9030e2d0c5ef8203153612c608e91b888e3000c192c3fb0b1e3de2183c0790c620c1c57c8305100a21241928bdf08d23e5c61344698e8e188c12e8678864b01e410d821d17fe2a6c1e7855b0ca90c1e3188079060e2f7c10d821d040a2ffc54d8bb90086019c1e78f110ab630cc32a88451e8e0ff4293851d168207bc7fc430780060fec1838a9b04162ee414e84a6860f010c413430580c23f8214fc63d094d09be7a784a68293000c5ba40658d42129a003c65f1759000e13785510a6e0fec00384710006308c554806520b246044288b2680cb14dc0018c23000e2aa4137807918d213dc57587f30fee3d1c40c8fb3096231b45a49005178e081c603871d18dd000e318800704de01e40018a9b041608745dc8bdf0d621af46148c2715ee21147a38fb30a1a30cc8028b4080070194318853704de154400387450292000c313905901af0c1c8c086fa800714dc13780070c6201940a4860f00f2000c31186bd107e035c10e846917e9000e1378537000e18c4032814907aa01e414f8003156208745fa400389ee11a455c871d00062ad214fc26f0c62001c14f8c730f962ab214fc00704de1ac43ce863100f20a7c6a38c76853f18c4234414984a22a5c35e8835029211a460641498c4e2d0c2478ad080cb18c429b826f000e01e4199821f0412086c1288a9b151e2174032862716861c7a032ca9b0666154455884f710062a0c802873c800f14dc02180650c4e41641e781e316fe05240038b1b04362c6435e825b1652123c55f414980f214dc1378065079e2dfc3188bff0292082410d8bb917be3d346148af7108a3d1c2868b41200a1a04619400780f214dc137804300ca40d41718b7f0fe21fcc7a387f70f563f340038fe080cb14dc5bf826f0aa2162c2be8511008601e41b583610c62156c0328c2d060a14345a6829f1ff2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4c36647cb9dca3cda02fc05f0f0b0704464471f841e07e41088cb080bf017c34c867b0f41001e2a88201000e22d236ec76f04dd017e02f86dd09e21c7c26288b48e3f1a6402f867b0d2a1c7c3c288e68e3f1a6402f867b07521c7a36ec69900be19ec92584c90d2a1e1444446b182da06aa34cc0fb119d0c962648ddc80bf03ec26186ad00be133c0cf892480bf017c261867b1f461b74795405f864a1ab435884c301f619ec1c3805f1e560e541e6405f80be1a6447d405f870e017a34cc5a3035a172441688730d310c9626180fb0cf6233c2d0832507461d52192c8ab06fe0f6c43b887b1d7e2044860874b0b8622ec3718551064a145a3d0c3a31e551e7615d81d91a21073607381cc8f0b0e9c38fc3150df3154400346dd874e1a5448746a987320f02302c00304cd160630285808d430e04120819a8d33227c87588ce8a47148c1ee83db1b7a371c20e8dd28d0305d46b0467586ee126a2dcc3790935067e1ed819f1b8914b60ca88d08a430f741ed852119ca10742158cd281f71d8c07d452187ba0f6c74085211d2d03ee2dc90f707ba007c1ef802501f5100629683be81f71a4426084010f3e03ea332c3b5054d1936416864b9d762cfa200c4d7080118fe1008627112110061ee83df0b72100231ec3a5124d18be05e81348c4f197c4fd461585a6423a2fec3e51aa5177632f808c8bb3107c64a45d79dae3b322eac4d71bb9174e1d690e08ba3197c368419f87ba373c0cf841d1bdd173e1d383148b9b32640fe8d928b4f065446f440b9c16102a2c3c82f1d7e43022adc33b06f23bba29ac59d0b42168c2cf85348a830ce4777453f8992172229bc5a1219113f624784fd032d13e679b890c8867000c5d48c6504222fc2212c08b1935108610881f91c990fde2ab88c086a70eb47c240d990aa1e8406c4201882e005c00f808d04010c96014801707b60f841fb816c84030f741ed832506a6108435f820088433a44214843f086a3a121a9c325084a1afc1a983dd07b6108420d842719ad10961ee83db04010fde288859902cd0c9619283f686a70f741ed8352884333442198cde883336fc6e4841f19250fde1ee83db07ee335466e841919c50fde1ee83db07ee10942188e8287ef0f741ed8e89083e3a5215ec5a307420af20e6c3b11d8507060e081951f1e165c7c188da83830f741ed81c109f210840e68b6d08320fda27cc3dd16de107420c819f16fd108621081c107be0f8427c85370b9e17542c9453787ba14dc0cf806489f30f7c1f085d10bae164a210c1c107ba373c26d841b07ee37a20e0c1c107ba0f6c5b48dc51b762d9c21084f91b7d06560ca841707ba0f6c29f819f0a8236ec6e0842b0ab632322a0c1950a7e067c20b8541083e107464a855b803e005c0464541832a105c1ee853f1b8e067c6e58dcf086e323c2198dc907ba007c00b87351b56022c096821b1b31067e1ee819f1b8e1afc6e7419f8a82105c00b841f0836156c6f48c99033e1cdc6ff8db91f320c7c6b0455b8a82106c39886bf1ba115061ed8dc50d7e36f229fc19507ba0f6c26d85230e6214dc6dd84211b7d14de21684191b91148e1ee83db0a4636ec2118dc08a4710642178dca89b70f741ed8dc50832373a192c32507ba0f6c26d4521886e457226dc4db19a2108466944db885a106c66d4325886a0c92233c5230ee9104e1c3853e832b104c4648467032a0fde1fb8b7316ea13e46ee419588ce22d40ca84db1ba214dc290836d1175065645a85370a42119c0ca8017004a030c2ad858706da15022c3cdd10bae37a22adc5210ab60db45bd8b790b5a3b4a2adc017032a009445a80c30a6e119c2a0c895015613646824537916a14dc2b588b4882714842098467116a172c2a88537899e001a29ac3dd07c223dc5f788fa8a4322d426785208a4f15c42e44523815641ca238c80f0925070623881c107b617442eb8b6916ce3b4a290c46708e30f6c6de4467916a11c4233856d119113e62ea85cf1da513c61ee83df0b7613c2233c4710aa2117423344f181d212e2233c82f0ace119a258c3870799119e23385c688e3130c0034469873a0efa233c5a10b3e167426183dd07be1004496445d870a10ee3d78ebf20461de2209c82f0f5e3afc3bc848f17b9100634884b687ef17645c885d90b9a174c5c98ed286db13dc27c80f283830f6c6e241638382058a192c3dd07b610ec2148e808613197c04543078252453a166c06b1f8d0a9627e8ae905de3bf2137c38b21b505266ce8c93020a34aa032c0651bbe37442118dc8813f027c6ac85251b99027e29185211abd01e66ef8d9d043636ba032c0651ba6109c6e34065887210846e540338b2a1772001c03316ea000c2d380650c5201448b540658006019403c8629107e15f42c5851520a101e6001905300ca000c2c385a705c601e4279814908b61164222826f152e301c6018c0d1802183402d809f181e19341058bb484df000c0a4845908b6161c137864d16fe087c1048a8e84df000c0a484590b4e3c7c032c06500662dd2032c00308ae3c5a019c00300660194128c45f1e2d0196001858700ca192c261836c80cb09bc12880650ca6000c78f85a6853f0e1476c8bdc84df094401980030c5215f42c583cf060d09468298002813f1b4c7d28f610dd901960198003029211845bf403384a2000c032826f013e) (ReplayFast.packedGroup 6 0x176a121c5450a8e1bf40b88f6a847b09046bd823d1b41090612182411ad91ff605680ab11a51fd603780771fe9006600c800f01851ea65c281b48f4f0e6415791c48f2b0e6c15b8ec904891e2633d8f2a8f0b03a480b47598ce61a223a2c4c909351c7e71f84bb02e219ec53246fb87ca131c74741198f4e046237cc3830ce600b236dc5bb0d673b0c8ab85228d3713b40bb85488d3316b42a58549094615e42ed468986f242e41e046518b421e2486045d7880e0f8a06cc0d90d05098e1bb85d704c516d62da87588c7f0e741fc43e78d361a5c1b54099a01a3e4201cc03907cd011e04c8047000d189e761860986a206a2282c6db0a0a1bea083cddb1a66041c64b46058ada197c39c400d954600343bc45c58b4638f42e242938c920a4c0f84007800e3b12300c007244d17ee0038ca68467001c11945f3800e41c22d3c0071841167600391e08b1f001c77d4585800e312a2bec007235115be00391688ad7001c501453f800e2c7229ac0071f8914b60038f7c81db001c07644bf800e12fa291c007157913e600390ca89e3001c34444e9800e447a253c0071e0d0f7e00390bc8367001c0d943dd800e3d6a1b5c0070c1100ae003802a86cf16d43ca431185960a8a091c12320010bc6022844b07e90bb603a81bb1e190bae1758c8f08363232175c435085236ea016c5a100590b6e02283f2835f06bc16d83e1042a2d8a106c2c3011506be5bf8b930d822dfc5c981af0e622e4c16d82eb0e4a15f42c583110c3614441068be917ea0bb45498bdf09ee10d4530420d80060bc454b820d15150c46001831103a20d9c1ef82f115150d9e0e8914a8623001c3a287470cae1822178c003041e08645ce42eb80060d641b382ea835f2dfc16d8b9300060d641b381af05d71c9418841af97260b6c5bf82f10e622b4c00383590e8a0bac001874706d615f435986bf0cb6195c13381af069218241ee81a70046482a178cb93094e1c6417844a78e622e4a175c73105c61c9417580410afa162c38c82f1028205b4569851085db000c5ed8b9905da2fd2178c58b0b0a152480e858f0d4e1afc25b42eb80060bac5ce8bab05de2c420d7ca43120219440d742eb85d60bb41788b1a87bb000c1ee8b99159a090c5f843f79426298c3c68a6e87bf08340fc8bb485b70f7c1fb8b5f17261b141ef82db00062d6c0ff8b5687bf0f7c5bf446f824e023a16dc46f17260b6c3578b5e85b711bc5af84a705b63c021eec00309d20f745d444e9847e08f457144db80060dac1ac82651f821812237c3df16fe0fde10883e180062d5a1efc73317250f761208ac487b70e6c1bb819b0f5e042483d43c996ba3af45d24355881e3f9a187c36306aa0c3a186c00701723f4a07dca1913b100a65818029192a080c6c54029843a0814643401789864802003c785002e03ec4678029061a1544003865f00bf130c0a14017802e22c434c805f11020afc42542018f520efa0e6c3431f0e09f418a419f8b6e073202fc05f0402067c39884d70a45017e3c2805f061b005c458405f861a22d402f83dd079213442f243c980be18042f983dd07b6134425d83c915ba19e432f846f02421b2a1e4c3dd00be134425d80cd0a5a1be41a1430d89ae13c20cfc4db033d098e1bb8468838303349019150804b0eb4273401f817a099200bc0250ede0b3c07d805f07ba007c00b83df0792098c1e6808d07c2070425b85b309b60c320e0c01f0bf600943b782cf03823c3c6748e6b0406392a1f0c4d707910f3626e8432879300943b782cf0122007c00b80870bf600943b782cf03823c3c2f9833d03ca45e41e4873719ee1c7c10e8e288793080431f8627056a244a0e0c02500be17ec1d5822f17d506562d0853e804b070446480fb004a0f3426185a70b42065446a81298b92434441740298aa2080445a4025879a135c1e4886f10221dbc0e088c902520f342618017004a031401485c90b96154429a43c98ede0f3402f86010be619e41e482d309ba1b2404887fd09d10f263b781c101f604a41e68017004a031401488e309f2232426185a30b9220b41ee83df099e0f2412a4029871600a400b85d302da143a1e4c8c90b3a16cc2e4856f105e080475f84e882530f343fa85991de204a4095818d07923b4c1ed83e107ee15ac28889fb0e5a217a2b5c18d07921664769856b07ef0704464859d079a130c2d985c9105e3afc27483f721fe22923fec73704011fd62cc838b004a2f022e6c5cd1b011fa63b7865f0e7d1ed60fd8db68b031cc46ff452181d60a8a274cf37120d10ce32f86ce879b18042f98679038223242c083cd2496017c3b787e8879b160402f83dd003e005c1ed83cd09d23a64746876f0fd2022c219841f19cd10ce4838017004a031468c8890879b10cc2c0801f002e1ff41e682d301161482219c66900be10cc3b786cc8867005c2f981e31aea007c2c082d3011610ca2c0c05f0c0217cc33c876f183910ce16486c11e4233a40fe8e4a879b017c30085f3220d0f2602f83dd094e133c1e48201120e0f3430085f30cf219cc21943c98fea1ed430085f307ba005c1ed867907920f3440c84cf2002160240cc3dd07b6048c26e85818b021ff63398906879b0d641b086bf0d860f321e4c35906c210cc35f86c30e6e0f22219c4330d8a31d23fac58500be2f323dac05f0f6918161b586048fd3)) (q (ReplayFast.packedGroup 6 0x1a4582809303de364404381e303ca0c2c07e83dd05fa0dbc1768b951a6609c455d41ef80a208240f78db6821b01d464b825f089601846f6407580a201d46f6820f1afe411c6db810d1abe400c128c2071b21043602880751bda3e9c1078d7f208e36dc0b882071b223ea4038810d042b08646d3420f80ea37b4106c20f0852369a03ac20d00c2094422b8de70416364428d8dcd0c62105c10a905300ea13cc4018d5e84a3082c6c8851b00c2194c03d805108e6085c28490531afd085610a821d1b4d0856028804f1716087c10b8db7116a35fa106c2171afd018602880611b6e07bc6bf821703fe325c1668d9083df18a441f4061843e08541048c971afe01664678d9080a301646f680611b4e01446db81ef043e08541048c971afe3644022862903c601ac1068b9483df01446db81ef00b237b422f851880a307bc0308da700b237b46a68b8b04a236441828c97079e00c46bf80510c52146c45a8b431b9a01c4686842b1a660a4c07f87f0879f09446c881ef060a325c02c82171bd90c16022845f1fd5094602c8ded1db607bc02c8ded0416094464b41ef80b237b40f78c97060a373428d820b1b210d5e10b8c96860b07bc64b80591bda0c1410f8db6860b01646f686311a9a379c0f78c97087e01846d38b8b042e35fc028904b1bf613ec401820b1abe364403a88b483df379c0f78d7f079e373402c8ded0c620d5c308877700b237b4318804500c2369c2868d5f1f323fe422d81211bb60c1469943cf808a112c8094357808a01846d380591bda105c21384391b9a376c036835683df01846d380531be618a45a18d0d091a21aa030c0591bda18dc6bf84590812373431881ef0a3a01846f3842707fa20144248ff31bf60f3c10d8db680c30184699845900ce18dc6bf8051080507be31b8d7f00a211640308d3300ce07bc201c45f011907be31b8d7f20a601646f6845908c2116c6ed84091b9a379c213863100c234cc31b8d7f0c52014432483cf1bf6183432a88451e8e100c6af8ff903de2352230c63708c1192678f81e48813116431b84091afd116622c8c968c6f01641088dec80c301646f68061042235fa030c0591bda116464b88db00d6146c2858dcd0c9201846fb8f17082e3f8456788011a1a213c0c286371be5236e02c8ded11ab08146c8486b9bb6116c78b445980b208746f640598852369c02c8dcd04be325c46f886a80b310a46d380591bb611645698f17192e21ae1078d7e88c33c5c6bf405988c201642618d548fe340ec6fb44298d8237fa086c00f00f6379c69984af1a1a03fc224854b013e24fc361813080b33534086806700e601c464b8dcd1b2200c43f88d7f0406369c2c08de711aa10a402c886b0955043608687f38b02379a230c6a71bfd04363f98d7f11be37347d48d911a9a118464b80310852236c6d38e1700b312bc6868059010604343618dda91bf014422448db8fe635fc2308c971f52080c6c8446180a2118404647f38fe236443f98fbb1b4e236c1078fc3192d236e7dd8da708c2083c64b47f381d6026a395c72b1b6d1fc60fc8da70fe2019c0908e1e8fe307f464b472b8e6e379a333c72b1bf5146610f8c96889f36dc10a8d7f00a637cc227845f08ca370c25ac4891bb5113e10a8d7f00a637cc096845b096a376c2468d0c825b379c32984171b86113c6e6846b025a199c6c88f4d1bee3d740208d4d0fe21fcc7a38fb90a3234ca333c63103fe08246bf8db700860f3c7fc8dfb0cce357a227c44f11b6376a46ec4891be5236e036848b1052343246ac06f00e6027a469c65b204d23461628ede8c1306fc0de85770c11004e009800f0301233e0218fea800306441ef800086530dcc19444338eda10ca302c76d0c09174e1c385d28b2b168c484455f8b2a157a34dc0411ff1108e2db869a860b108c18241eb8c3a45f20e4c1c903d515ce1cf857286530cd4194456b8b6615aa464c85b1a4517ee1c785fa846714fc11948c186e64482001c00322b122ee1c18b20916f02b487e434d873e0d3245ac003208112fe3b184be91630ebc3b382a6880310042e3401f8722007a429c853182d22ae110827d21d522960e88d93039e360413d82851b5234d409081fd1931227e0e88d930d5e363a33ac2d9236907060e091511a6209ec69043099db63642081c3770736168c33a83c102063812060c1cf01fa005401180c119fe0744680801d03fa07fc63d83091a1122560e881cf17ce33fa449c39d116d22461be8618911f0cdc19c89148133101c04c488b8aa6093a444d017003a009c09884bb0302005400e84070119220e0e881cf09de1ccc20543c5878a364a440c6e90dce17aa43ac7630eb921a619c83be90c30b4409a485f8ed21e7a42ec4df1fa116be2d790fa90ab1bf47c848538fca3aec43985da8e970cd4120c379169e1d2a11fc6a304d108f611e8d0b048233fc11f8d028bb7088484f90ea8abf16ac2af85da90a30a1413e8e30909b16843aa483b90e61f6c13b8754906b07641568e109057168c122413b8276381a2eec1cf03a23d1400a801d105617746c181fd0cbe023464445dd83a2005400e81f9041e1774643482b839e07447a28015003a35ac6b682030bba321220cc76d21c50bae1758418903307440e784ef89de29546c581fd1af1136646e8f128867136421941b1856e06c2266c5ad099a) (ReplayFast.packedGroup 6 0x3f3c11b40078d2a16cc02c80eb000d01662728563054600f628d803d2139015e27285630b66103c2ff405580521ccc6d48c990406364a003c5b300b201542b184e5000e133c252808f235a17fc01486b50cb608dc1b540078d2a015c2d9805900c2001c1d5876f1dba436a030c0f7038613942b185b31e2e01ac7ce80610a8d01ae7ca8f0d0a2e1bdc81a4061881e01542b1870b0a86016c28b804d0a6a13848c290a31ff5016e37986f70466416a003c69500ae070c2d98059011e158c0038f951f3a3d14390840a800f16cc003805989ca158c28d85ff1789001e02a853501e2023c27285630b6601640038f450816016c390854480b73d14205872d0892145a02cc4e1067e102a02ac1c30d2a13942b185b3039e009c00e81d3002a07442fa860305420a8c1a8835f06c203ac02a8057011605ec7ce8547095a14f42cc8a9504ca114444286790479015e27285630b66101c7c8865f1ae642742f286cf0d361c5476040558bea00540e981cf09ca158c2d984cf094a127c09183f50b26166454a82eb04ca22343fe80c080a713947fe861f0ad501462cc84a71d81010e2708534807b146c07c403b8d9e198c36840398eda177a01ac05d012a1df2001c0511b8600d46f68003083a10bc21b8dcd1bb6325c01c8da70a36047c1844039806a37b40288dc3000610dc64b841d1b9a01b420b803a800700f46f980390006325a01cc05b1b2200d46f68b8b171a087410f82171b4e36dc02c8d7e800700f46f9805b1b2200e401a8ded00a2370c03580031afe08446d380570259000e01e8df300b63644035803900aa37dc01a8ded1716014c0c28623008641946d38d0d03ca142c10d864f1b6e37340018acf172a0a6c699405b806a37b410581ff040a325c6bf80531b4d015601a8ded00aa369c02d8d91041607fc64b80531afd016e02a8da7006a37b45c58b8d00b601647a683571afd015601a8ded043a081464b8ff11b2100f601a8ded00a2370c02a8da7043a081464b8d91007a01ac03083071bb5018602884891b85015601c80511b8600d46f680551b22082c64b812d08ca12d202ac03900a2370c01a8ded00aa35fc10b8c97025a01ac02bc82908ca015a02ac03900b601446e18b8b00aa22d4024803c80b700d46f68db7089e146202ac0351bda01446e18b8b171a003c0358c97043e36dc02a825b0079015612c81df03c60be42f6828b03e100e60288dc3006a37b45c58b8d0072325c10e821f0416085c6d38db71b2235fc02a8ddb00b237cc2478d0d0092096c09586e511690166311825d176e07840078301207d01560288dc30916343446e80351bda085c0c28d7e807300e46c880351bda01446e180591afe08446d382a91a1a1fe402a40598072016202bcd0d00ab122c6ed403b842202340218d7e807301446e180391afe00d46f682051b4e014c6f9803b007b123c686403b806a37b4102846f1b4d00e601a81ff1bd900d601a8d91007235fc03087b4807300e46f387370076325c01c8de7206e357c02b8d4d027a01446e1803d00aa36dc152866680af00ec64b80391bce40dc6af80351b22411c18e8db6807300ec64b80571b9a419c0e78055006a36440288dc30aa201c46a6905900b637ec28e854b0c2e13dc255806902821a6c3ff83df1df200e2038c07500aa01446e18dfb0c2e206c28e8070807300e468640718076325c01a8d9100ae373402a80511b86016c6a680750de237ea02dc0351b2200ec64b80571b9a18ec02a80511b8641646fd84f71006091c6af405783d6419c30e81cf203a19048b2823280ab00ec64b80511b86105c2c08de7085a106c6ed8dcd00aa35fc26b91d080ab01446e185811bce10b46ed80351b2207e4086403b813e094401ad02f192e01546bf805b00aa35fc8178c97006a353480181ef0e6e1cb46af87f71bce37ec09e87ab0075015602a902f192e015c6d381051a6601c47d4405780aa40bc64b8fbb095e34cc07f8d0c80ab015c361805480b7084c6db4055a05e325c0288dc3006a353401e8da700b634cc02a80930ff61e640418219086a1caa049cda7205e325c0f782191b6d016e02b902f192e01446e180351a9a00f42528dcd083e016c04187931df22ba40494057a05e325c6ed809b00ae36dc10a80511b8640bc64b8ddb0136015c6db82131afe12bc2458d0c8137376c64b8111020e3eec6d34057a05e325c8018d5f00ae01446e18431006a353401e80830f263be4574809a806b190c01a83b9192d00d601a8ddb00a2370c1068d7f0912122c6f981851a19027e0308db6806b00d41048463089a027c6f342098fe600d428e8857013f400c04f41ef80a2370c39b872d1bce2bac6fd409b8e5a37ea01ac03500c31ccc6ff40359b6e40bc64b809b1a6607bc6ed810700c201446e1843100aa00d47808ef71b9907be8178c971b6e0864086c6c31b4d026e8178c971b6e018404d40939bf601d63928dfe80c32e2c5c68213043235fc6d3804d2042461414782fd1d9d014603a8c9700a22b4c6f6405180ea325c030845b021a01440498d7f0422369c0f78d451b2107be0498eda80a3024c6bf8075192e08446d38051009e209a049c051012641646fd409380c2105c0868dcd0c6201d464b845f1bce024c6af850d100a21247f940938c5201d464b8061082e04346e6863100a2013c5c58b8d0282))) (q (q (ReplayFast.packedGroup 6 0x86c37e85290f1620c400785c7118d086e00788c705220a2c10d88cc8517003c46383d507b20a4429488170b3e0f4c1eb87c7031631146178c5d05162272148c51d0e0e2334148887502fd0a4600788c70b3e0f641ea82930a5605d4148429387b20f5c40b87c703160a467d0889c851f0f641eb818b1af9086e2cf83d907aa14a410d878b069643d2146c37907b20f5c200834b1af90a2e223823c82470e2c1d68122850f1dbc2e9428585a63bfa12fc1e90659086e1ec83d5043509762d6876d20e9096e21f8c9884b30f4c1eb846684a30f4c1eb87e31e6d08f643184b3242500ce2b48032846f0824119c5251555064e3bd90550325087e1e983d921821bac27f421d9b7e0b6c649400fa18a15a47c185650eda003a10dc1e120ad08660b88784801f0f4c1ea8dcf1b8a0fcc1f8800f1501085e1ec83d70b4a41fc54f4215880e0f8c5fe8e3f09d613b435384a901ee0fb407642139e6e19cc436880f092d08463b984e6841f16c42cb85e0841b11fc2358473008a022a104c18b07b20f5c2ba87c30369081e2038fb1228d08163878f9084070adc82f41fd8dfa1b8c30241fb880e1c7a0fcc5b7213904ee210813a8093012401541f39d7621cc45541f1832a07be77a889083d70e7c0f482b5050d078e02b8599031a101c0f141e580ae16cc2cc818d0ac613942a28f9103c710440d78f7308fa11fc00a41e187ae0f643e341df9c1e065a0eac391017a23420e9c07310850746768819a839f165c42e41b3856e3cc20d4c1a9199a07f470941a983f6081c65041a19c0e084c71d41678056059c0b680b7237d061e1c881a8830b039c15141418e0e18fa096c4c3112501464e4898d02aa277200ac01500a104ae00a86da800300540004047802a011a093c01507cd048e00a86b282430054186411f802a17ea088c0150465043600a858e820f00542c24105802a15f207cc0150add03de00a853e81e3005429a40ed802a14b206bc01501d9030600a84be813f0054291409b802a13e2049c01509e1022e00a84e881070054253406b802a0f7a021c015036500f600a836a8057005401540278cd240e200ac0150bb9008e1b98892803b02bc7c08aec802b010c0e881cf004e005409385cc802b020c02184d70262009c00a80230106010c26b82d3039e0074355808b00d607fc01e406b83a2024a01ecea51a361234753401d803a3ff425d86c70352069480e8455071e035c58483490b06223c23a402380860b4457240158046010c1688015019201ac01e889880d7009c687403d80860b44165803d015e23f201ec027008607440e78d931b0222940ff8df90d5637ba013c06b0106010c26b82d305a20b2c15581d1039e1abc35d86c11ffa153425d809b024e22545f28027013e0304078803d238a23f2078c39907362392060c0430596235c01ec48d0079027e48180af11b1009e2fa81d1002a007401381cf03520694178838f01ae20dc2888729111e1a7204dc6c1103102567278e2503fa33b2035c0430106135c0e7806b024e222433d86af0d56227c6c081ff1bdd024e7288e4b091a3452045cd751a261234715408380860484035c1d1039e01aa03ac4c91e65018633d90aa80b7132444940598b461e52029d0912181010e00a801d010e07440e788830b9900f60e881cf1af6363469781ff050a37ac3558df0800f015c27285630b661a5400382cb008600f432f86c30cb61adc25e84bb1ffa08dc029858505be418c5df4053839e181c00a81d10c023aac205872d0a2100f627285b30ac6014c7c880070596016c7ce8f2d008600f402b805880a316140284059858a1a5402c86c50e721bdc82d84ee80b312f423e806111060162030c58500ea13ba029c05b0086001c16285630d2a1c2c38e806100b2014c36340618b66001c16282cb00b6158c38b870b007a015c26786bd046e01841b580750c560fbc277808b00da3cb484e407580ea48140ef4061839e007400a806080b71a540038043007a158c16282cb00ae020c385809311a61d0437b905b012a133c35e8237030e016c2c240958d8e2b942b54093810600f42b184e50d8a1c5425d8ffd1d821444203841115ae013c2124083807a158c27285b30a8a3e4478f873f0e7a104436286ef0de6416c2b5805b802a109201ec4e50ac616cc01e4043800e0b1416482cb03860a4407b828d052a010c02d808307c22d6c0ff8b7e8107197c0d7405b8ac617d400a81d5039e139402d865f0116020c1b783f508161cb428b851103423ef41c9408396aa2d640fe8a8480b7005401381cf00b6101c030405b8ac616cc0bd909c80b32b943634043800e0b2c02b8059080e010c377858500b608dc35b86bb011e020a021c059000e0a5414680f701e20b1416482cb0ac6014402187470bde08dc35b86bb0e82031c44380930a2e0bc456b80839b0237bc10b8c9880eb2b5c038c04d0a2d010e2b1800703860b2c07b8059095a101c14882c500ae16cc0388f9d0e160dac03a86290a2e0134021906c80eb158c14882cb09ca01d414a828d059206bc32d80830a2218ac2bf86bb11a6024e7de833e8107141c1f781f280eb196c2b1851707de0182038c5631e1a145c56b8f2d00d713bc36085cc80b303dc00382910596158c0e180570b6646b484e8f0d00b216141b585170cb60fa41f7862900c3022c27740598d2a) (ReplayFast.packedGroup 6 0x275c084893f047e26442d789ed05920eac20989cd0422268c3ba83a90b521eb475d81b709a61a5406684bb0866215c15142118b620ba4108835e8187275c084893f138242344c883610186268a1b0c7750f5a3aec8958ba513d9030e84680c286bf26cc83c89e481870da456c85b1127e264405589c10ee2174c17489cd13ca05ac5cb801302aa030c87781e919f90d6616483ab0ee608bc1abc4d30d2a1b3c32b8bea86a715b4592434b859e460a1a4c2b1044e22ea1a2ceb30ef10456110906902290c262b684cc821327ac1848109127e275c1a489c10f8a0d121a4cb5d0fda20445dd819513d90d1635289b2865b0e6452e43238ce602b4436886f101e20442938494861b11fc8b7430b8eea1ebc4178194861327ac18481c302110c268958109127e27044f683ad0612264415290f113650c262d0830903e22732184c76f067a0bb44d991191f56446c26586e30aa22c944ef42ed8ede0b3c258410993d624fc4d182070212275a137c76305d908de1bc8058840f0de415f874482070f6c0818101021e47c202dc379056e016a084c9eb040e437449f820704de27b408486dd132104261d482c9227226cc8858109046d0c1e3b7907c84df24fc1378206860336d4417426f8ede41f41378300860b0ebc3b390e0840f44ac49f89a3138227b41038ba4860327d450e92210f2d081e75d820685ff1eec3de877f0fb2469217ec3ad0421009e016802706290be61bc82b311250bc63b484d305db3c0c34887090e1a026c088865b0d8d0b6e15790d310390b06157881c85070a0c154c3a903163aec43983230fb50a3e3b787e90cbe1b4436c86cf0c8a026a146c3ab04b31dbc77f42518f5a21943508bdc848700142d483a906e60f043f288730eaa1d4c31a8b170d121b9c3748fd4847f1dcc13742378ede36a210fc2c1067a0bfa101c3a903b619c474e40058406001446641e18f5a20b4432821e800b2eec0f0800505e206241ec83d7047e23d42cf90f903c2001411b88ed06ee150211fc1e10406440c47c423d880e373a11bc1e1040644ac47c827f112e001417884c904b1049e30d812683c30bc42d1800503120f641eb83850aea1f740f087b710de20bc10fc19b20461722060c5510181080e0028385000a0bc410187b7033616841ec83d7223a20bc2e481890fba21bc811421ba0463a72101c00505e206241ec83d70b4215d20cec7110e1600f20b0c4e52361027e1cc820280e707a47184047872202f40d5400f833a05840058047013e01cc0fc4005801e001446342178b6e022c0e24005800a226a104c811032903062c18b08809f07940f1910d07c5001602780050182082446688b91162154c45f42098182233445788b906f2154c45f870f042622742d182090005084e3878874818315441e98213119a085c45f855711661d8c06083e91b89085e2de809d0e1e139411e854484272334109889d0316168c0f087bb167e22fa109c70f03c908261ec83d703160e6c3ef82090fca0c7c1df4005809e001445f8553117216642ab88b30b42154410d889d0cbe085c4578143099221fc56e85bb01d2228c1098626842f1dbc5c7821684370f641eb818b20fe0ea411b4207905a06520d2c6eb0e95038e41684c50b9102c63a987550dfa19ec10340a185b2090a04ec5b715b613942cc818d01423b040d38513034a1bcc1a8835907d614141e8809d011502862db84e502b6058400580a1011600ac20681f8801716dc2728599031a06fc761862701160d847ed400584360014451867304a10016027821b01c621fc2d0855107a6002c00283d90bce0f541eb823b07222b748e580bd034615e445c814b0ab222cc10f880b1026124c2488503016219a43cd884705a2137432f8ff3026a1b2c2598e96843f0f641eb88730fbe0d2c42a87528437038c43f85a107a60f641ea83d70986131445984071b9e2dac6dd87df10ca3cdc4518add239602f416885e520a608fa071c5a107a60f641ea83d709920654416882f0fbe203475f8b65171e2dac5b884931e6e111435c80a511463c5c3628268809f086c44d82a905e20be4027828f1139013e027887f0b4216dc07188af075a0d4c09183d1117205dc10f88a9099243fc16d40e3874616841ec83d507ae35f41fc828d16ee2dac18f85391665013e02780e311460bae1c8909281c7013c2d083d307b20f541eb8f370ce643fc432886d098613143ef880f1166062c24b840701c6029461c8c1301d2117c09840e381c6068c05e86f911c1038e1c780e311d2087c478404f8b42052c17e804f05d622e410f82ed031622a444e82950b6e03740df8ec302f2022c1ae812121d10bae2cc815b05d50bf60a582fd117216640ad816105d70a3c44e85b701ba06fc175862685fb0f4c1ea82ed0316306c60985390f0a2272109c0a504250be62d083d907ae0a3c6be88f5068a00b4339890b054a246c19c828c85db0f641eb882105d90bc600788c685db0f4c1ec850085d702cc04540e38b32472c0d280a501c50b7e1d7876b05090b6e45182cda2aa03b2154c21b119a003c154910312550aa61479103177623d2152c76f059e4682150c2d10c5d0a56276817702b240aa149c68b06cd0a3e2d1828e85230b147fd428b81ba1822109c3d307ae084a071c3d307ae084c47040dd81c60374015421b801e231c2cf83d907aa)) (q (ReplayFast.packedGroup 6 0x132c02840ed831e06bc0b585b30b7e166c0c38d4b00a2132c6e886bf0d5a377c07684a5094206fa076c4230b6615146e48341083a10ac0768dbf008a324a0c3c26100b611420b6c4e50ac6175c203841700ae13cc28e81791bd2070c6e78f0f1b261e047aa4167928e25ec3c689708287050c0b3841d0bb1059e6e58437191d050e6dd8dc108563232093c191147d028e1058c9880c72854535809f14b5000e28e83fd07fe18e40318002803300640378069014504960b5874901ae352a07fd02d0971035e092893c8147347464180ff19f50286203914708da049c239409d8d8a1afc190404d84d609a402683dc812b168c8f7400fa206003a001c0030a763582007c0d71286028404a80d70146003c04e804f1261027604e83790b4240a40a185c9098a25ec860897082870e74416901f1071003e00780d70142028c04a80bf86f20e742d08749080202de19a893681471684050809501ae25cc26285c9105e3afc0e280a3009e254a051c0d70142168404a8973098a17244178ebf001e0712050c0d71286035c04a82d70146028404a82d708ae035c4ba895312e60ea42ac84c50b8a2b540b880cd06a9028604a82d701ae0284051c749151220e43f7839d06f221a2050c09505ae115c06b897512e60f942ac8dbf01ae025416b845712e625d4262855907f21e8437e867b014214e4166830d02be1122050c2950b6e45941c8843906aa103c07780ed01ea153c08680bf22b502764ab81a512a1025606b8943012a0b5c55b85990ace035c1c8809d1ed2069c0b3840d0b420b5c27285b3009e254c4a8839d066a028204ec0950ace027204ac56701ae025449c8943014624c405b86fd0d1e0e742d083790cda1ea43dd83331d7e44d4371865f0e7902de0c585a1155621dc43d8ebf102246bc89a85c909021f1c27a893c8147028c2b3842f0146035c49c839d0b420de42b383910dfa1d4c43b887d1d7e1fbc8d7913502260efc33486e30556050c10a80b702ee068c134804d02d9050e19982ab0e82461c1d840a381ae24e416680a3073a16841bc86fd0ea621f43f78868823f21f43f788771d7e0e741bc9135077e1b8c1998b24812b035c04a817d0b8e20b441788391d763afc3f789430cbe159c08f81430389047e2b383f90dfa047c0b8866d1261047e2a58459081a047c0c3409581ae250c22d856701ae0e442d083f90b8e1bf441788391d7e1fbc0518095016e07141ce811306f246bc15583bf0cd23b7c1d8c33b07cd050e1ce811306f2050c15584c3004d07164ba90c112dd025621185b7072207142a584590a920d741d8840d1e020f6c22781ab0082013479f80948147159c05180b70722111c8db81aa8147108c2db8391038a152c2c1845906ba10341ed81ab0146043222dc0d7059a250c2b383f90dfa10be2178f9087f30e8c1fc44598af240ca0fcc56303f1046608c85ca88af2bec46443638e2a1c741894017802e21ea187cf3f06c648c4187444782be0c3205bc0b7088d115619a89d0861b05e40bb830c88a310d44e8444f8af213b4358444d8cb2197401e444b881e1c442a544498b6e0e442608d3b08fe06ac223c0bf011511162c585e9035d100e1d38402885b15ec051405b885a016a21fc4eb0dc110867ec854e83670dcc0d943db816e0f6a103c5b307c644342a2405986f2016400389c481af035c210820713b50d568b284390e221a341aa44398136044432d8cba883f168c4e8841f13d1013e2b184e5009d108606b8207084110be1c8857909da061c0d380bf02d9108606b84210ac613242d185c902c220b2210c0d7032a20b475d8873105608843368aab21d6033437e867b0842109e0ca882f1d7e109c4e3442182e245944dd83550446044220fc4c9083d102e0ca83ef905a20e43f783c7244503e6526840b14a5035e07c80d7134e09961ce85a109920de421040f9933a035e1f7842f01ae03e48aa89d081f303e44e840d7801e0e4421a80d7017e068c0268264886b27144f482b710cd10be1f7800f072210bc05f91550346013421a81c300b510d61c88265085910be1f780d7085e035c07c805b80b626e2218c379112510be007842d881610a61b984c911260adc4df43ef93b610a41f79155138d099611782c504c90fbe21489c701f316dc14a82cd01f210b41f7406780ce06fa216c35d22ae0f7206bc5b707623b0c1e8817701ad10a60078195105e3afc213d0c113a910962b383f48837106c5134421857e3cc220fc5870b91106e514840ba1823bcc0ca44098dd60902007c3910b32158c0c3800f034d047e05b811e8807271c4ea84c90b42014e860805310ca1544130887307eb133c058430d81160f7418643ef861a022a166c29505990f9e1598964842b133c10a43e18b461e3c41541d186ee07421efc2ab0d9104b6155812c87b702fc01543d986ee0dcc50343d7a05246ba1bec37d03350cb61ce832c87ab08441af42fb8f5e0bea1dcc7751ef60d221b0cfff0ee9030e49f810901860ee44d188bd06c227042d789ed07a70afc1e7c5a907360de43448b17078219bc33587e510e6432487586350da600d21dcc6a513660d843e289c086c3027c86b8990806b1a0c4278360800b001401a436b800a2202006c0050019072600281c886d300143c34361800a208a1afc00510490a8e00285ea842300143c140c38186) (ReplayFast.packedGroup 6 0xf140518dee828b1dbc00141279e023dbc2a541258b66159c32f84cf080e1b3c36891ad0d1a026a08fc9c913c619444ee4055811e0152078c9bf0ab226f2049c1a9195d01e62a7871b0a8d017e3a8873c80a31b7c2a285490822051200bc68d01ee10e41f684568007000c049400f8ac60582001c00f0006014400b91030ac6001c0b3401780be1e7c00b800300a2003c8b2856300ae02fc6f484390cb60fa40478def04b601e2033c38500cd000e001809380a224e2001c0170006017c0288de904c2133c192407980f2299a033c87702de21ea02fc01700be015c0c3405f801e005c03385670cbe16cc00484cf080e05b4235804500bd019e058801680c711ac022847280a3019c02880630126005a071c6cf0d9a195c04d4093a2ca088c04982c5000e000c0888de90cae1b3c267874880cf014400b800f0446459404982c5045e16fc2d98007001204442cd8b0700061c4420784451f62130409380f080a3005c0288003a2ca158c2b38457087218b432b840f016237146f78dcf0c1e107432a8f9f00050146031801705c6019c0288b8f023e13cc37b8dfd220605f40718105072e37d47f286131b26049420b865f1bde1d043198ff30666211c42c86ed06f21b541df87e50fda1f7c40884810b9104960718fe522ca023c0bd80be81c71bdc8b280e2823f01446f480630e92047c32f87390e7e1b8c1998240823f1bf4387811e80a3005c0288711024a061e8b28009017e10e41f4808e824b014438e8711002e45940078009022210e46d88f511fd1014600b805109ca3e44058405180ce005c00780b10cbe16cc20384cf1f62026423584b700221abc0284067802e018c28e81250dfa1c3c0338de9023e1bdc6fe881f1b26061c20b865f1bde18cc7f988451e8e12ac11e41878e22207c0479165022205ee0ee85cc823f1d244a1811f0a6d019e00b80090b6e05ec0bc8066824b018c09281870cca0e5c4a185a1023e10920c3c125002e197c0b6417b871a021c8a791b900820c3a0b6c4070012051e2678ff70031049600b916500c602c46f487490dee038e39c865b017d02c6047800880c7018c00380b0817f015c08840b180c6005c2b1916500ae10e4088881f03ba0fa404780090b99018e03180bf0162005c1c682c501c60c0408183770992186405581950b92172c3d98a350ae20db42384063817e02c40818377002e038c092805b144a0e74031412581621f9c3d790d881c745941bb838d0e1e1d8c15385b505260d6c1ae83950d0a00f40ee86f51e7240f418b80a50666052c0ef40bf8f8a084c1cb80638162003c1bb8063186220e2031c37700c602fc3f38c2a817f1ebc75f8eaf0992172c27d913480c7065403140b1816227f441c40b1801e02c426481950b92168c88189f88163003c0ca82131329016e15b86a880b30334110401780b6001c00b9103001e01640b680ec80b7003c00b80e3001e440c02d8427017d016e007805b002e099488180b1058a31c202dc00f0f8a440c092805b017e03e620180f8824b005c00780e382d6035c6a7405b8f8a003c02d9103086a049200bc00f002e051c02cc0070ac6440c02c8e8b02ce254c4bc856102c2038c4b9416789ca16cc0b38195105a20bc56587af23d5059e5168a57029313241f040b18292040c04f8a2480b3158c881805902fa250c1ce8101099e158405889451696254202cd10304ca01644d34149940a08dc4fc4125824a28220a3c01701fe001c881800f01d9049604f8a4e81db03b449c8101872e250c2d0893b125e0ddc49b8335098a0802076c0ed0992276c2d085c9105e1ebc3ba898a81ff158c20384cf0cbe00641f5846a81db03b42d080ff0996172441c87ef057e044a07fc3790992224c15b89bc81db0e5c22a91fd0fce1ebc4e88891132902fe5358a5f0f1a284203cc30b1415012610487ec802f012400b8567035e1cd4393871b0aa2003c88185b30b7e166c03c84c30d8a1ae42e5882d105e3aec75f81f5017e04042a7858901da095407f410182e2040205fc943017e0712080c0ed0cda03fe132841a81db107c4d3407982d603b403c816b01ae13146a44079899635246ec8dad05de271c4cd840b13a1012600b87310e36159c00785bf035e16cc2cd807901fe1b1435c810107a206fc2a7835106ba03d407784ed04d601241334101831e16cc298847f093e022c761835106ba44a413540ff81da13146e38dd301fe10741f98dbc81ff371c6e9841d085636f40228c9081db05ac0c3816680f3063c2d985390a5e10840df40178b66003c00b8407099e197c889846b008a006402fc05f00a3414c78c867700a1017e357808717fa01bc25d40519ff609a470080fe8033133c20385b3042a022c0778b12802f003c0928079220601441308019059a1bf4082871907ee03b42d08017219101460b58d4b0322014436286bf1b3a377c02f8dc908221294695814902024094683405f883a10ac10e4019801e049403c91030b66098416683f70032112c2a484eb0136044432d805f01db0a440764019824a0b34028816b0b6600641058545028e05ea105c16b00a22c342df859b035e128410542cd8ab227a420589a0841705ac0c340ed84c205ac076818780a213246a440ed8ab2018c21489ca80f3440c3e280ed0e3a1c640c381910d8a01e2076c7c501d906460b58d4b1ba2)))) (q (q (q (ReplayFast.packedGroup 6 0x81c031811d0af213b441b4079899224e2037c5b3080e159c8d6870f040a34b47d8809909da451c050806f0d2e1134031802b01c2021a033c009008b130c017c567080e197c8898019005e051c2358063104e0114310919280af26ec4c591030ace276c00c85a1074e2754033842480830e1421d882e805f16dc20385670cbe12e410690cc803313942d98407099e197c7c891ad08d60fa40ce80f71d5100260049103003200bc4e289990b420fbc2e4402f803226ea014c33302f9006688180090052006417c89a68053440c0048e8b115a276c4ce85b3074e3cac12b818b0b9202541f0867b0cfa19fc416882f1066033406a80d31272135c0058ebb101a20242a684bb1612274c0da8acb07f611dc2a887c7027e1b5c2b189d507ca12442498443088200bc30583d480330e6c2d185c9105a3aec0da88390fde47c40c585b906f2488c13a831b0fc1002e26890888013002400580b88023256c059896c801700440048003001601e400c87e70fda3afc40891af0b921684339896280330b044994011801200443324009801600248e180e9072e27142d08fa308621724094867b055620b441c89a910e61fbc26b84250ab601c400b89b88013470c00480e900160de426b80b70082022a004d1c300160e6407485b706f2135c16880b7003213948e580570ac626540c8818901b603fc03886870d46041c014800908aa274457f83bf09b2076c16c87e51e2e123c3ed8d4104ea3982004c563001205bc0464029817600a413440718ac6015c2728b091ffa11f40838511177e418c83786ca803327a400b84550812274200bc4d701d2459400b84bb2112103c0624017a2ca0b4426b868d002e03dc21c809b0cb60fcc3688567003100a678b80708017002c001809300521684094800b000601e44ae40db9a86392c13c8e6a818b115c21c4029805225e205cc079126902de7d188930cf609ec13e84bb1e0234e2059c5a1025102c64d48f05130d02764d48aed130d022e4db87a71329014e26e85d0808303a4479878506a20d740bb8179024243a40d1808b0082135c098400b8126276c2d089bb073e03a404e80650016271c02989d4813b26ec04989db0f0a05e40bb80e90b420e7c2d9898b09ae02744d68f37015e19cc432886d10e6203c3aa84950cf611dc25e409d80d62182049c66523860042005c5990b6e002c05c862680cb16dc14a8065017202cc06e808b037d01962db829501120a2c04580dd00c902261c7815f0345006620384d701d20064299806280f3440c03c80030052168403dc129135901e600191d508621a948818003136d0196761835d085a189a02fd1650dea00f2014ca5721e2292a00acf011e1e1a3425d40118022159c2038014803744ec86640118162078c0088567002b444c26781472276159c8918e3e802306bc0f185b30006019488180151e92006c0088e1b22860edc03c82010af216242c684e50dbe20dc1c9836f04960a5c04e84b6802b05140f18065220603342d9800301ea005426186bf00be0f440fc807906a215e401488c5024e07dc2a885ed0b9620bc75f807b0201017e0328015093e063c88181af00be469c076405f80ca05dc0dd814503c6005435f84c301ea063c88180cd035e000c02f85510b9600a441788391e1e3afc3f785f90bda17dc170823906de0dc403d8943038a0e8c05b83be80f70fc4881811f028601ec08c91d501f2276a02fc14503c6019400a86bf01ea16cc19f80290f223c3c2f6805e802b019407a814503c6022414e801503f208040ff4089828a078c2d98003096e07d404487310ac61b2c88a81fe8113078c2d984b703ea162475485e5028a000c8d68fb1032217fc01e87190126187c365401580ca051414e80150e6a158c0ff401580ca000c125814503c61a1c14e8177037603d4077818f220606bc2d991ad05c20dbc1c9801503fe0ccc0d4406583c605142d980030412440c03284c30d5a13041a0847f00f205c40448f95018a042c15e8e3512b210c44a9406583c614cc8818209028a16cc25d900d0cf601e40b8808901b606842b181df00ca1bf44aa8f9312f908260f18145202e05e4299913f0051040608081c4828f159c32f81472225080638e87350a9507d638e87351f61078e0fa84a503c507fe0018092835306a43a481a1126a367413d8d88835313240d48dd083eb101c780814503c61afc0fa81e3080e1afc88184a3028a000c199871d0e6a077c2618f01038224d40d48ac283c7101c78081450006440c19f809303c603b2049c09303eb023c19041df83ca03b20eec379080106a6130839706f20efc3f688110b92168402a40938e661cc451d808f20d62bcc2648749012506863a489350b9e250a00ac0570029051600182d480ab1a944db4003800601540a2907c832316cc78081a107c501560a28003059e44fc02a8090831b049402b85b30ac613940c68599156e064408385110a2a136c80888410c36141c0b3849d0d910156092805482fb3afc0d4417ba1de05ea014c17d005101160228f188353428417d417ba2e205ea0d0cf011fc506463a3905c830f3c5c560826682fb46e47a2417ba27a085a0b7c06900da42720b6c9991556271209dc13b1c1a38cc0ff8e6c82cf139436781670c8e17fa0b3c6d100760414083873882c3380400890a48127024c0d481a08147) (ReplayFast.packedGroup 6 0xd22039c0af1fba2bb2007c9d9001e01cc77482c513de025c3e289a4812f0de411d88c3205246bc89a86690cd6025c4e780a92062250405280bd0406264a04bc37904e20cd42ad88530fca079c75d82a90652088404b8705045a0daa039c00f04e227644da807314ea27bc07f89cf0152250479b80df10c903fe79b8ecb0ab5029e1ba834680e726944ec89b50736013e33982b90d11003e4ec800f13860b6c4da8bbb13de013c4e780a9128202244c982b30152250426b82d11386044c3f3845d228201ca044c0650111013e1bc8399066a0b642ad874b0fca1f9c37486eb0dce21cc3eb85731d7e279c54f86fd235e27ac33581e50ac6264c8d9826303b605c40a9814d014e0724193400f93b20de44e189a505b626d400789cf01fe27bc2d49125009e0acc84b87e50506059207fc0a901fd013e4ec8399224a0acc1dd400f934a013c4f7843d0ab63c2c86087e513d6003c4f3404f85b626d402780ff80d62502027c9a5009e440c63540df90e6037a07cc9ab232226c207acf05132903be07780ad01562612077c92f015e24ca076c555033103860bf8680801b04f400640df833e2a7c4f590771381036e15983c2807b196c01e4013871e1d0c1da85bd00863e848ab8863172e004c2f9859d021a092c06583630ec101de07484d70f0a3ff425d8b97161e01dc0864089872202f4168808903462b740ac857701ba02e200fc2cf003d035637b918a80870e4405e804280d7135c13740439f42218c009804303450006161874307663ed4117838d0d3e42c406f800100d625842d340d38f9614da03dc599017a0e44168807a8193002406140b9837e091c097408585960a3203dcab70356056c03d808307ba42ea03dc0e5010a04ca030c7e504a2287a02ac79d1311002e3d685a100c1002600481c300aa01ec4ce800b000624c404ac6a5132d01ee458800900aa269c2d080b9000624c44cb82c909924464146898280ab002488080c90016000c03d89db00aa250a03dc003075201ec2648095126501ee2d185c907de01ea064c00907560b2405c84130006168c06480030b4600241d480d3012a04a2069c933135606541bf8d1f105903264a189b7099204a204ac4c509920252062c0d702d633ea060c2cb0b661a5426b90cf017f1b3c366847d0cb619e2046c695059603ac05f400b80120b2c075869509ae04dc09a800b221200fc04640b980120eac16382590171002e075800a817f135c84c40bb870a078205cc76f001241f4059c2c7075603ac34a84d7046a04d409b803f0191028e199825e8143260c4cd90791341026619e828e803f0a141ae908f003d024e57680af03d9018e1c1867315da02bc3d687b3180a1f6c3e7824c8037004400d40518b660e2c2b183031ed20484072816f026d007e1c580bd003e4674287401b880e159c26791132246006a01dc12522ca115c071868d087100be2d9856300a10046267802e801300ec0498011099213142618009014225a479b912b1d7e25b4031802f129d02562d08f0507063cdc3398865005a21cc2a8875307ea1bf43a481e5128d00ee049823b00221314261800905a6026404a912b14b21dbc01d409580120b4c049823b00221314261827f0ede00ec84580948133002416980930476004426284c3013244ac3b7803b13c5026600480930022131426183a704fe025201dc4070ace197c029803b23ad02562d08f3710ca3afc4398063084a267a049c0110992024c00189328127028400884c500120b4c049912b148229643b781248127002416980a10022131413f876f0126285c0928a228127002400880a105a61dbc13f84c509860ea404a838b050a423c1ae91410132024c32f8a3c81430044004876f0986450475c4099817a007c1359189027102562d0800905a600442628095013227c450d845d10ee109204cc76f024a267a028c1670cb602fc8b2870b0dde014421f4095898a130c031845d130a1dbc092898c8023025400180090142004445880a301320c8c52040a38012025400180a1002206544178ebf1e6e26a2008d12b0021028604a8003001222c405080a321e226da051c095001222c405083e10ede000c2d083a7032a20b441788730f5e109405980b7075a46841368ddd0d861fe40bd80a2816f43c44cb40b38eea43c44c240a19286000c2d081291265026679b8a40812b00243b785d4812747047a2408790a234f413d8d3880f3278c1f289e880e31db41a9406f8006030a033c7630525015e1c38304809f0cd40d8404587361ea200cc3850829005e2d688fe8013002402b8019002e440c2628079098626f44cf89e30316168c0318379087a11740e69135235e2634240804f0f8e13d44ee40178032002402b8bbb099213142618067137a278c074839905b616844d782d1002e472c038898d0cf611746b8401793ba005c0d289c88033002402b84c3008a01bc2b3801900f2130c04385a3012610940fd887b019a479a049c5a3031627144f48379056620743448b171f0e022e3f3848109ea1f1a043c0791332269c2d0842505663c9c43e407987320e741cd8a2480cf000c49982db1269009e1bc884b0556009a031c5a310ee1eec4178aab21d619b411085c70dfa19ec0b880cd0181015e0048057098a274a02bc00900ae019c261806f0ace101c4ed8079133a197c88980190e3e)) (q (ReplayFast.packedGroup 6 0x1ecc3d2801113a6131c15a9110802324e43b6803d133a134c107898b0eea1eb443980ab10be276c1d3865f0022030c2d2801708661b4433d86690eae07f460240178eda134c107898b0eea1eb40c4885f13b6169412e89d509c61f7c23d84790cbe1ec440a87b30f4a1f5c3e8887301560e9c45682ab002e3014334866f0902121436383450236140c33d80cf00fe053c3ab82110e061bfc1af40178ada217c4ed83a709a61db437180710c0a0ccc37e87570cf60d3400b80cd03d500f63b6893909a609bc12e8f8313b627544e985a9098e0f9401e8033056a398201ec2ab00a100e626f82d1007226747c180e9038e1e1409a803f1f3100e64dd84df05a20bc44ed876d0b520e9c01e88770f7619b40b880390d9a19ec3ab86fd009e159434c404f967e275a01ccb3f13ae159401c810508b100f626f82d1214e262c17889db04ba275401e89d307ca1db401985a903121ebc3bc900f138e00ec4eb84e30f8e120c6de403d84ba27543b685a9214e262c16884df0ada049402983cd13ae19a433b867b01ee138c01e88771ee900f64ea838503121ebc75f87c70ef23b34807874f0906121c0a584fb138e1b8c744838d05ba4822018c007001e013c3b68031073a00f449a8379057e417c1e089870fca165c43985df015900f6018803d00c60adc03e8113013e1f9443980a8815b2a7c06140a98eda134c107914103d22a7c72580c3098e00444c6407d8eda027c4c1839109a609747c189a103261bec4cf4063873a1db449883790566207458b86890fce1ebc75f84d304ba083c49e892f21823abc27e845d126e13ec7478ea30ada115a01ec063079200f2028c0810c7900f60d6876d056620743f290c31d7615947a0866c806300c402880310eda0de401e80ad09a60adc1cc876d041e0de43cf901b132900f61cc894312621d7406582b30dfa19ec19c81e907761f943e887d7051100c605484d300fa1db4018803d0bc643642b287ad224e030a018c07d072209bc01840ad85e2269a054c2f1138901f6178894280c7229c1e9893480a3271442f8998809f001c00784df05a2429c3b6804f073a01444c383391bba0a7c24681da80a31db41598da8809f1db416884df05e22714159833903d2365485b8d830e6e42cc367403d85e22652017c39d0f5a1ebc0f9907a801f001c007803d005e24e44d6804f0ce6165c3b680ad04ba0c244ea89d309321e8c45b404f93163e0c576804f13a500f6017805112660afc2d789b7114209c41e7803c80a300bc2d782b90d4a0142018c4d304ba3e0c0c989e300f2023c018405192860e743ac404f9d6222da01ec1c3132d00c6263808119a500be83b84df0b5e00bc4d689db133a1db420c898b15da1eb475d8221019a030434a8ffd006100be83b84df0b5e00bc4db8997083226141bb876d009e16ac2b280390abe15e44d88acb0f5a21943bc8eaf200e408c01e404f936641dc4cb85af1e1626da019c85b1e461b42017c419005e0e74027403189be1a5418484bb10ae0c42017c5af01e9003e003800f005e26ec4d486a5126900be8e790d705b624cc04f8984801f001c26f800f0eda083c058800f09be1db41078f830b6200cc01789ad136226bc4c2839906f21e341f28ddd1356371422e86250fce349a017c00f09be1db410783830ce6089c16d802e801f1db400789a91e0a438c4c3400f801e1db426f8031135a26dc4cb843d235e44d42d6825d21c626c44c28f0b1366159401c857915961eb43bc8eaf091a00f627d8ea280630e0c339822705b61064017c01d1315003e42f81cf0ed2003c4d4809d1332261c33987ad015e3aec6028b3f0dc627043b28565054e1c3c033868506b61ce421f803c801f073c00789ad13160e041138673003b0ab4049400f839e003c4cb801d220626ca00ec37907320acc7e5400f8ce600744c1800f167e440c4c8400f9d761f941604007801e001c183800f000e0b3c4e1802f075a09fc4a080a9139e1dbc152809113260ccc3ba839f05b207a415a87ad0fae0c9c0b881bd21de38da017c9c3001e001c1678389118626940c583a5005e250405480d1139e0dfc89589ef0b522e943dd87bf0f7a1f043d787d31d7e1e943ec887b0eea264c3b782d90efe0894114822b00a2063400d89e713c21bac2638ed50cd219bc1358267014a075c08b811505ee09dc03e803102a21d5c1b487050e020a8a028c9a5074a27ac635870703720a04198402f801e001c0178615139d00be4e189a5074a0b3c1c4837f0ede007c4c982d900a227bc03182d9005e279c19b8eea805f135c0174063934a16a416c837f031627ac6358b3f0e0e05a43dd832b0f5e3afc3bf82ef06fa3b54112908680a31dbc4e189a5074a062c1678389075e22c41a589eb18d605fc3ad8333167e0bfc6b34007801e01440038413139d001e02881c3136a19cc1bd89a5011a250405681d9057609243e487cd1d761f5459f89eb000e279c19b86eb05e501460078051134a018c4e780a904fe2502031c051134a26d44e18227001e19cc06f899303120e7c03140df8ede26d41bd82e3075a089c1c5828523420e7c4a082ab23820b6405681d916a64182028c9b51386003c02889cf015218544a04051874a062c113837b00c6264c16c91a30fc20d3c3dd88710f9e2cfc573834913d61bac4a084d713ce0b4c0284097a262) (ReplayFast.packedGroup 6 0xddc2d18399058201843f380191d761ebc0068eac8043192c05d400d836e01740068ecc800b168c75d83c71d5a06dc0ed826302e60012007c9b90042002c4cc8057001d008600589bb1332168c01a8987006e008400489c101763aec4398ead0a4a05b201bc9990ec6440c07089c0800b00dc00240358016266401a800f801e271201ac9bb00422b6c3b18551012603c4387806706ce197c342805f0e7100864cc85a30736004619c81dc801f002478589c08017003c00582871371002e007800b1375003e007827f0022002c4e3400f8022002c007801ba256271a007c00b0022271c007800b0022271c00d83ad0b76455c1e880091e3a0604010850e803724dc4e8830b131100465dd800b003600d413f898b00ca275c4ed8089002226b201ac01b00160a1c4c589db074e168449c85bf0012030c26487070ea621ec4088adb006901f639d90210b8100d607d85c2803700d40058009012e09fc4eb801b00fa275200dc38509ae1bdc479878506b60d440b88a9f0e0e21dc43c87af1d7e1f6479b874d135a19a4168801b01460c4a04bc27f13b500d60058035061624e41d68f0505da24ca01ac0091286276c4f684c9075a167c88c82ed136d004e2a989e88017004c00589b88027004c8e180348027002c01a8013001227444c489cd01d2135c1508a9f0f9626aa009c00b13a216841cc807e8017002c009803480fb1c1c54f88790f1608644034013801201f404b8013130d025e4c389c1138a022400889a880fb002403e8bbb138901f603e89c0812726fc2a989c0801700d48e1800a80ef1e9c4db400b80ee00d4005809301122652049c00b073200244f6808f8b3e01fe159803186ee0744344848d1e61002e03b8035001600c403282eb017a455456e8159051615dc06e8b2f01720de40968130806300244c8803101b5002e03b803501d20ddc1cc82d109ae04d405291410336002c0e04077806a01fc0328adb011e19ec0328076811f0e6416d89b3136e26c42a9831480ff01fc040c2db130901fe3d38009136626dc03ec59f00b101e628f87de80eb1c1c12b4071953e1c1c43b83650f5e043c74e4063899210c202cca9f10e602ea02ac2b7073201d201acbbb00aa271445383390b420e5c1bc8aff1dde090484b86130fca198443985370da61c1401a405586720e5c1bc85bf1dde1f944398059153e015202cc943056e01644db807500dd0166878894280ab0024084405387164702028c2cb0d2a1482027ce371fca39e2026c4d7038d00ee1bc8335077900ae072802a80670e7476340258f722cfa00ec2312175006e1c6814b02ba065c05281391e96013200bc78501d21fd47fe90151fe900468a98f36801f1dbc0124007800e003c0088359003a0bf416783890ee6134c895908d04ba013c00b8983126226840c487750f5a014401d801b133605ac019899f02aa131c2fe405190e6134c2d680c30b4a138c7ba87df0cf611dc21986cf096e074c25e40178ee60e2416782fd003a44ac846804f09a6005c02880530eea1eb475d82210cda2cfc066817101861594856815708b21a1c0ce405380a21dcc167908d003a0e2417e912b009e16a41d4825d09a624f402985650076006c856816b126e035c019893b0af20b64375816907ca064417a831d1aa1014e1d482cf01863d048e3870701da066449b893b0aa20262028c773059e423400e838905fa44ac02783a9031609742698987125e263c5d287bb0f8221ec02885650076006c8568989006626342bc837f05b2131c1f281910efe39141398e6080a30ea4061803102ea3dd4076867b08662632027c25d09a6250c4e28995134e1dd406887ad1d761f448a08b4703d60ad40f480c3044a34dc01d8160803b0b3c3b984df09aa005c2738f9b0e6e1c8c397835b003a1b3a01cc707138100c63838990803b3e348e480f68023003c0038011003a08fc01880c705921dcc0778039130a24cc028804f0ee900e63b9801d059208fc01880c7082600440298aed0f5a3aec0e1825d00720164050405381de24bc26986950d9a437c02a4011803a104c11f85af04ba0042027c7ad1d76088406680398b5a134c34a80bf097900c600e823f01650076018908d018e03bc01c804f00a200744c389990ce616c41438c0505d226e437589be80a326144cb85b1050e0ba40b580f8803b01447c1808f18f619cc00e80811319014649885b1050e0ba4062404f81de013c4d4809d130e24d433987b3180a203c371825d137e41e424c89b9137a0cf4038404f8b52013c4c283611265013e027892f0ce60072018c77309be0b4c26a908f1f361cdc36786d12166437c7a2401d8702089c018801c809f025c122401d844e24bc1c0801c807344ac4db89c512860ee44ca40318562024a008c9b713a2265483c89e8801f001c0078011058a1db4117803106a20d5a018c03900621db4162822f09a61a547c190c304ba013c367909913a6061c39b89d5011e17e45e283e502c5013e3b682c509a61a54071403f8676262201ed19b244500e6162822f0b5e134c3e2869500621db43668669007246bc432803d073a4924344403d90e63aec77385db0536426201cc4d30eda3e0c12e8033128601e415f8d9680631a5426980eb21da0c4200bc65b0cee1b42008c007001e00c44dd8039007a26743b6893909a6083c4c580ab0eea))) (q (q (ReplayFast.packedGroup 6 0x5400bc0110012003c45389c106e600a412189bf0556005c04c89a8802f135c2cc80bd008e2adc0ad801d00f600ac0998083137a01b426287890975004e008808b0b46004c4e289db00fe2652009c0110b46004c05089bb1316018416880bb09ae01c40f985c70082366a009c0110026000400489c113220f640174013800200442d18013002e26241bb80bb00e2027a00bc011002600561bf809f00e21f9405440138b46003c01c8987015a29e2008c01100260044895806304fe004600880151332005c0c189a6802f0044000899b133a002401289a2802b00444ce8015134e0b6c00c4015802200044cd899d0012268c00a82db0052265c4d080bd072201ec2cc8ab70356025c4cf815b0b9e131401580868023070c8e1801701420044059805e802f470c00880af00121e1400b817105b6012a008c0150012472c02182d10021005600a899d0046266400489a31306009c7828996804f009c85f89a6804f0004012899a8047260c00489a30732023a00ac01505560b4416580af004e2eec0114027935a26ec4c5822703b201ca011c00906e600dc058859f0062008c03340158002005401389890f8a3c144d5402781ce1f140138693065e0614030817103ce2302013c7c501ce002401b806100a21a542dd84d7219e12ec23b8857007a3c140c4859f136e0e7432f8b4b01761d4c03c8026807b00044c289950ce60e7401f8afe802b00540574031801200dc2cf808100ee0e64018845d0156413a00ad1c306fe000400480e90f0a23cc26b804d026a0e5403480a5002a00ec0e0867b007a276c4ca845503b500f6004884d10ee1ebc0cd8991004a262a01dc9c1137600944e2403990721fbc417837f1376261c01e89c4802f00e44e2401384fe00244d182df003e01f2008c0af001a002426b80e90f0a23cc02682a106a201a4123803b002200540d380171fea197c22991c10275004600485bf01f6154c0098373137e00444d8404b936e26cc02589ac81673b948e64039801226ec4d4803901a500ee00489c113ae26cc1968673055e00ea057c00d0016266a043c67b05a2135c129808681570ddc0c480af01561eb443290431d5d02be17282e701e500be044802f087a086a056c071017502ae1d3883a81530dcc15990c6814f0de41eb402b803a00aa051c39b0b46062c1b991f10936172413a882f10721dfc75f87ef226a0b9c60b40a18012275a039c38100e501ee268807a803f1dbc00f408b8736022a006c2e30019007605a801c804f0e74013409f8732073204ec4c9222e1dd2027c2ad009d015e1bc8056813300b479b409387360dd41608093039901761cd818b080a138c2a9882d0fbe07341a183150c7e093c23c847b00ba18d406c409380e21f92045c3a9074a295a022c4c9008900b6339886500e200b2044d1f1093609f47d140719d7621cc119866c800b0ddc2ad80050fc9015e2d18003866a000a025c2d9066a3db2022c1ef0b9100f614c84688067030c014c5870809009654f8eb50ab50046157833500650016081839b000a072c154400382ea0112000c003004a0b8c006805700220004004804b00522b6c0ea8669007a0e840448aff06f21d34432886f1d7621cc4088ead0b8e0c7c5558012807b00244d1899d0126027a014c003004a0b8c006800100ae00240258011058603f40318089071a00a44c883390079018e004804b1346269c02c898280230094171821f0019000e02b82e3001a009410f800300de3ba40318adb0022154c202882d1d76019404f808b06320afc7a04063804a0b8c0068ee90006015c037838d043e0b1404e80630b3e00a478580991329018e4d38931130601c4031409f8282269a04ec065131636d43dd409982060222012c2e3001a060c171800d0826015c04c807d1e1626dc0128f3680fb01f48a989a6813300244d189ed13ae029c4d940979346155c4cf4013802627b2049c9a10aa6268a045c0110742222a044c08913ad01f679b899680cf04a44db405f953e276a01bc0371321015e17181c3001900660358996801b003400c800b00ae1dbc19e83870a3a02441e582cf00be0d6c37b883d187a01f42f885ed0e25017e0088405105a3aec4398b3f153e269a008c05f1341003600c800f011600440498067046e167c0068adb00530e341bc8f0b167e05d44a189950f7601141688028801b003c00c808b0022019c0498adb1e16232c4db800d1329024e00c800b00221d8c28e80e080cf024c033855300bd024e2cf876306f2024c2a885530aae277459f81750cbe1eec0228ebf06661fac89a4093873247da008c00f01160e6400c859f001600444d3809313422b6c03f89828127154c159884a8023002c04580190b3e003c3b1809313421bdc00885510aae267c32f87391fca3ae2008c3990021024e1cc859f0aa60042045c00f0016267400c851d0b7e022c2a8855701f6274c044865f0dee26743b1806501aa1ce40ba87bd06661bf43ec825e81170e948fb40899e16276a033c2b30631019659f899c80c3262c78289ac80bf3c2c4f440379e0a26ca00cc01900121854061403581763aec43981b70506213200cc00f0016002406189d71346168c1cc801913220b6c01880bb136607cc03589ec8033168c0c5839906f20b6c4d980bd09ae09bc2ae89ed056627940e685910936044c0458688801b) (ReplayFast.packedGroup 5 0x2449f4005800a002c00489c080170044002800b001e002c2cf8016801700342cf8013002e005400581f10022001400a800b004a280200bc011000a005a009c01500060014005800112ce00944b64011802a16ec002800b000200444df8123001200ea008c0150006002c0048032801b005413f8935000b0064008800d000a005413f892f0b42002402c893e8023001400a800b0022006c0248012803700340088005002a002c0f8898a801b003400cc005074e03f4004801d01850036008801500060e2c1d6812b0019004600189390192005400280250015001600a800b003200040028009132a250c0088044803300540058001000a00244a180110992006403382a513b500661cc81b2802b000c00a8999002a006400d80b700de0e9c00ec4c900e9006e00a8001134d006600a8930802f000404e8a04802b03247858014801b0024061800d127a00a449b400f801e07c44c34015800227140a4894280270dcc02d40018002004c00a8a750015005600181830026003c00a8013001e005c0378055126d005e00d80139776000c3b1801706e6440c06180190026015c04a40198ec63c0c384870d0d2209bc04d81110032130c32d83df0935005e00181832256005a00cc06f0b3e3ba43b1912b0ebe09bc1ca84c323f23cc200bc99d127205244dd4015800226ac4cd8595126d004e0bf8f411ac100462cf85a113d9000e002912b000500160018011001200144f680151382004c01b9139132100560018011000a00244f680130b46002400089cd06fe0ea401a8990800b023400182d30002004400a876f003e02440298004802b00442d1801500422652009c2d30ede007c042861500a626cc4e088351399001600289d1001e26ac0f48707009d00161998675138a20d44db4003800a02840018011035a01ac03287b92399001600181830006002400289c105b601ac4d940058002000c002800f05b601ac4d5400580ae0042001c00513b600442d1800913da00044e883730005001600280111e160282002c001002200240028f0b1399001600982710022002400a88bd0486001415c89b2800b004400480051322075433480a6800b09c40028010802b3c2c0084013800200440048013002a27b44e289db13a20b6c01480a3136e27a4262807b13c5005600980110116000400a80a1138e26ec014837f13aa005c4d6802d2399005e2cc8009156e01ec02389d302b6131401580871e5500560098011011600040048017002a273416d843d014626cc86084c513ca01ec4ef40158022022c00980170002168c07e8093002a26ac1bc808900ba13144e5807b13910056008808b0026)) (q (ReplayFast.packedGroup 1 0x1724064882d10e62a7c000c0010012269c0e180048013168c00180fd0012030c264864d0b91000e001800b000a00340008f0b128500360e189308017) (ReplayFast.packedGroup 0 0xe00042648002800300042d0800301fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28225 : (runProg 6 (evenMask 217) (s28225,get4 s28225 0) p28225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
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
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h27 h38 h56 h62 h64 h76 h80 h84 h91 h102 h103 h120 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s28225 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z994 20),Z5104,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1788 u39 39),Z6500,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2516 113),Z7489,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u20 Z160 20),(R (R Z3976 u12 12) u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1161,Z5966,Z1161,Z1161⟩,⟨(R u38 Z1927 38),Z6742,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R Z2808 u39 39) u56 56),Z7733,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z356,Z4318,Z356,Z356⟩,⟨Z1344,Z6152,Z1344,Z1344⟩,⟨(R Z2158 u46 46),(R (R Z6933 u16 16) u80 80),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u27 Z3012 27)⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4893,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R u29 Z1508 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1014 20),Z5224,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1823,Z6546,Z1823,Z1823⟩,⟨(R u113 Z2554 113),(R Z7538 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4061 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1196,Z6000,Z1196,Z1196⟩,⟨(R u103 Z2008 103),Z6799,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 Z2867 120),(R Z7790 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z385,Z4568,Z385,Z385⟩,⟨(R u27 Z1374 27),Z6206,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2197,(R (R Z7069 u16 16) u80 80),Z2197,Z2197⟩,(R u124 Z3087 124)⟩,⟨⟨Z716,(R (R Z4930 u12 12) u76 76),Z716,Z716⟩,⟨(R u29 (R u27 Z1565 27) 29),Z6366,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R u45 Z2385 45),(R (R Z7429 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1111,Z5430,Z1111,Z1111⟩,⟨Z1839,Z6584,Z1839,Z1839⟩,⟨(R u113 Z2604 113),Z7584,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z294,(R (R Z4100 u12 12) u76 76),Z294,Z294⟩,⟨Z1229,(R (R Z6042 u16 16) u80 80),Z1229,Z1229⟩,⟨(R u103 Z2029 103),Z6824,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u120 Z2884 120)⟩,⟨⟨(R u65 Z434 65),(R (R Z4746 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),Z6256,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2232,Z7129,Z2232,Z2232⟩,(R u124 Z3104 124)⟩,⟨⟨(R Z773 u80 80),(R (R Z4973 u12 12) u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6422,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2440,(R (R Z7447 u16 16) u80 80),Z2440,Z2440⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1139,Z5610,Z1139,Z1139⟩,⟨Z1860,(R Z6652 u64 64),Z1860,Z1860⟩,⟨(R u49 Z2682 49),Z7644,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4195,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1304 u91 91),Z6082,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2083,(R Z6855 u64 64),Z2083,Z2083⟩,Z2942⟩,⟨⟨Z503,Z4807,Z503,Z503⟩,⟨(R u93 Z1492 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2270,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2270,Z2270⟩,Z3263⟩,⟨⟨(R Z931 u84 84),(R (R Z5016 u12 12) u76 76),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6458,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2485 u80 80),(R (R Z7469 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3656,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z998 20),Z5126,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u103 Z1797 103),Z6516,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2521 113),Z7495,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3996,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1170,Z5974,Z1170,Z1170⟩,⟨(R u38 Z1936 38),(R (R Z6781 u16 16) u80 80),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u120 Z2817 120),Z7741,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z363,Z4345,Z363,Z363⟩,⟨Z1349,Z6170,Z1349,Z1349⟩,⟨Z2177,(R (R Z6940 u16 16) u80 80),Z2177,Z2177⟩,(R u124 Z3026 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4908 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2322 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1056 29),Z5261,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1827,Z6556,Z1827,Z1827⟩,⟨(R u113 Z2558 113),(R Z7556 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z261,(R (R Z4071 u12 12) u76 76),Z261,Z261⟩,⟨Z1200,Z6008,Z1200,Z1200⟩,⟨(R u103 Z2013 103),Z6807,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u120 Z2872 120)⟩,⟨⟨Z392,Z4652,Z392,Z392⟩,⟨(R u27 Z1382 27),Z6216,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨Z2210,(R (R Z7074 u16 16) u80 80),Z2210,Z2210⟩,(R u124 Z3091 124)⟩,⟨⟨(R Z721 u80 80),(R (R Z4952 u12 12) u76 76),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1569 29),Z6384,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2398 45),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1118,Z5459,Z1118,Z1118⟩,⟨Z1847,Z6604,Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R Z7604 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4104 u12 12) u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u120 Z1236 120),Z6052,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u38 Z2045 38),Z6829,(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R u120 Z2888 120)⟩,⟨⟨Z455,Z4762,Z455,Z455⟩,⟨(R u29 Z1474 29),Z6272,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2238,(R (R Z7194 u16 16) u80 80),Z2238,Z2238⟩,(R u62 Z3176 62)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4981 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1654,Z6430,Z1654,Z1654⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7454 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1144,Z5732,Z1144,Z1144⟩,⟨Z1864,Z6664,Z1864,Z1864⟩,⟨Z2734,(R Z7659 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z335 103),Z4203,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1316,Z6094,Z1316,Z1316⟩,⟨(R u109 Z2116 109),(R Z6862 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u62 Z2964 62)⟩,⟨⟨(R Z507 u76 76),Z4816,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1496 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2280 124),(R Z7382 u64 64),(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u27 (R u20 Z941 20) 27),(R (R Z5041 u12 12) u76 76),(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨Z1752,Z6468,Z1752,Z1752⟩,⟨(R u49 Z2498 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1002 20),Z5147,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u103 Z1809 103),(R Z6532 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2526 49),(R Z7511 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4012,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1180,Z5982,Z1180,Z1180⟩,⟨(R (R u38 Z1945 38) u46 46),(R (R Z6785 u16 16) u80 80),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z7748,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z372,Z4381,Z372,Z372⟩,⟨Z1355,Z6180,Z1355,Z1355⟩,⟨Z2183,Z6947,Z2183,Z2183⟩,(R u124 Z3033 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4915 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2326 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),Z5276,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,Z6562,Z1831,Z1831⟩,⟨(R u49 Z2578 49),Z7570,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z268,(R (R Z4080 u12 12) u76 76),Z268,Z268⟩,⟨Z1204,Z6020,Z1204,Z1204⟩,⟨(R u103 Z2021 103),Z6812,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u120 Z2876 120)⟩,⟨⟨(R Z401 u80 80),(R (R Z4734 u12 12) u76 76),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u27 Z1386 27),(R Z6232 u64 64),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨Z2219,(R (R Z7078 u16 16) u80 80),Z2219,Z2219⟩,(R u124 Z3095 124)⟩,⟨⟨(R Z745 u16 16),(R (R Z4959 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1593 93),Z6404,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1122,Z5532,Z1122,Z1122⟩,⟨Z1852,Z6630,Z1852,Z1852⟩,⟨Z2626,(R Z7626 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z308,Z4124,Z308,Z308⟩,⟨(R u120 Z1243 120),Z6060,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u103 Z2063 103),Z6839,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u120 Z2892 120)⟩,⟨⟨Z469,Z4771,Z469,Z469⟩,⟨(R u93 Z1484 93),Z6288,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2242,Z7217,Z2242,Z2242⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4990 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1658 u80 80),Z6440,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2469,(R (R Z7461 u16 16) u80 80),Z2469,Z2469⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,Z5778,Z1148,Z1148⟩,⟨Z1868,Z6674,Z1868,Z1868⟩,⟨(R u62 Z2752 62),Z7673,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u103 Z342 103),Z4227,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1327,Z6114,Z1327,Z1327⟩,⟨Z2133,Z6870,Z2133,Z2133⟩,(R u124 Z2976 124)⟩,⟨⟨Z512,Z4828,Z512,Z512⟩,⟨Z1500,(R (R Z6317 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u45 Z2303 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 Z3309 124)⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z5058,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R Z1759 u102 102),Z6476,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2508 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1006 20),Z5211,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1819,Z6540,Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z7525,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4050 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1190,Z5990,Z1190,Z1190⟩,⟨(R (R u38 Z1950 38) u46 46),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u103 Z2829 103),Z7771,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z378 u16 16),Z4530,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1359,Z6188,Z1359,Z1359⟩,⟨Z2187,Z7011,Z2187,Z2187⟩,(R u124 Z3083 124)⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z4923 u12 12) u76 76),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1555 29),Z6356,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2362 109),(R (R Z7425 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1091,Z5306,Z1091,Z1091⟩,⟨Z1835,Z6573,Z1835,Z1835⟩,⟨(R u49 Z2589 49),Z7578,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z284,(R (R Z4095 u12 12) u76 76),Z284,Z284⟩,⟨(R u20 Z1212 20),(R Z6028 u64 64),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2025 103),Z6820,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u120 Z2880 120)⟩,⟨⟨(R Z405 u80 80),(R (R Z4740 u12 12) u76 76),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u27 (R u20 Z1418 20) 27),Z6238,(R u27 (R u20 Z1418 20) 27),(R u27 (R u20 Z1418 20) 27)⟩,⟨Z2224,Z7099,Z2224,Z2224⟩,(R u124 Z3099 124)⟩,⟨⟨Z750,(R (R Z4966 u12 12) u76 76),Z750,Z750⟩,⟨Z1606,Z6412,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3843,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1132,Z5550,Z1132,Z1132⟩,⟨Z1856,Z6642,Z1856,Z1856⟩,⟨(R u124 Z2662 124),Z7636,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z323 u39 39),Z4146,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z6074,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u120 Z2073 120),(R Z6847 u64 64),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u113 Z2921 113)⟩,⟨⟨Z491,Z4783,Z491,Z491⟩,⟨(R u93 Z1488 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2253,(R (R Z7298 u16 16) u80 80),Z2253,Z2253⟩,Z3258⟩,⟨⟨(R u20 Z894 20),(R (R Z5007 u12 12) u76 76),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6450,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,(R (R Z7465 u16 16) u80 80),Z2478,Z2478⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,Z5958,Z1154,Z1154⟩,⟨(R u45 (R u38 Z1879 38) 45),(R Z6708 u64 64),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7687 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u103 Z346 103),Z4251,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1335,Z6132,Z1335,Z1335⟩,⟨Z2151,(R (R Z6886 u16 16) u80 80),Z2151,Z2151⟩,Z2992⟩,⟨⟨Z556,Z4858,Z556,Z556⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6322 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2314 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3319⟩,⟨⟨(R u20 Z990 20),Z5072,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1763 u102 102),(R Z6490 u64 64),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2512 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z995 20),Z5110,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1789,Z6508,Z1789,Z1789⟩,⟨(R u113 Z2517 113),Z7490,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3978,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1164,Z5968,Z1164,Z1164⟩,⟨(R u38 Z1928 38),(R (R Z6749 u16 16) u80 80),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7734,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z357,Z4326,Z357,Z357⟩,⟨Z1345,Z6154,Z1345,Z1345⟩,⟨(R Z2161 u46 46),(R (R Z6934 u16 16) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3016⟩,⟨⟨(R (R Z563 u76 76) u91 91),(R (R Z4904 u12 12) u76 76),(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z6332 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2319 109),(R (R Z7411 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1015 20),Z5225,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1824,Z6548,Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z7546,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,(R (R Z4063 u12 12) u76 76),Z244,Z244⟩,⟨Z1197,Z6002,Z1197,Z1197⟩,⟨(R u103 Z2009 103),Z6800,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 Z2868 120),(R Z7802 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z386,Z4585,Z386,Z386⟩,⟨(R u27 Z1376 27),Z6208,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2198,(R (R Z7070 u16 16) u80 80),Z2198,Z2198⟩,(R u124 Z3088 124)⟩,⟨⟨(R Z718 u80 80),(R (R Z4931 u12 12) u76 76),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 (R u27 Z1566 27) 29),Z6374,(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨(R u45 Z2386 45),(R (R Z7430 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z5433,Z1114,Z1114⟩,⟨Z1840,Z6588,Z1840,Z1840⟩,⟨(R u113 Z2605 113),(R Z7587 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4101 u12 12) u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1230,Z6046,Z1230,Z1230⟩,⟨Z2030,Z6825,Z2030,Z2030⟩,(R u120 Z2885 120)⟩,⟨⟨(R u65 Z441 65),(R (R Z4750 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1470 29),Z6266,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2235,(R Z7151 u64 64),Z2235,Z2235⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z774 u80 80),(R (R Z4974 u12 12) u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6424,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z7451 u16 16) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,Z5616,Z1140,Z1140⟩,⟨Z1861,Z6654,Z1861,Z1861⟩,⟨(R u113 Z2708 113),Z7646,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z331,Z4196,Z331,Z331⟩,⟨Z1307,Z6084,Z1307,Z1307⟩,⟨(R u45 Z2084 45),Z6856,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2946⟩,⟨⟨Z504,Z4812,Z504,Z504⟩,⟨(R u93 Z1493 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2271 124),Z7310,(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨(R Z932 u84 84),(R (R Z5020 u12 12) u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1712,Z6460,Z1712,Z1712⟩,⟨(R Z2486 u80 80),(R (R Z7470 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3671,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z999 20),Z5138,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u103 Z1798 103),Z6520,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2523 49),(R Z7500 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z190 u84 84),Z4009,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1175,Z5976,Z1175,Z1175⟩,⟨(R u38 Z1937 38),(R (R Z6782 u16 16) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 Z2818 120),Z7742,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z365,Z4347,Z365,Z365⟩,⟨Z1350,Z6172,Z1350,Z1350⟩,⟨Z2179,(R (R Z6941 u16 16) u80 80),Z2179,Z2179⟩,(R u124 Z3028 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4910 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2323 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1057 29),Z5263,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1828,Z6558,Z1828,Z1828⟩,⟨Z2574,(R Z7560 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4072 u12 12) u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1201,Z6010,Z1201,Z1201⟩,⟨(R u103 Z2015 103),Z6808,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u120 Z2873 120)⟩,⟨⟨Z395,Z4675,Z395,Z395⟩,⟨(R u27 Z1383 27),Z6222,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨Z2211,(R (R Z7075 u16 16) u80 80),Z2211,Z2211⟩,(R u124 Z3092 124)⟩,⟨⟨Z722,(R (R Z4953 u12 12) u76 76),Z722,Z722⟩,⟨(R u93 Z1581 93),Z6392,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1119,Z5463,Z1119,Z1119⟩,⟨Z1848,Z6606,Z1848,Z1848⟩,⟨(R u113 Z2615 113),(R Z7611 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4117 u12 12) u76 76),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u120 Z1237 120),Z6054,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2048,Z6830,Z2048,Z2048⟩,(R u120 Z2889 120)⟩,⟨⟨Z459,Z4767,Z459,Z459⟩,⟨(R u29 Z1475 29),Z6282,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2239,(R (R Z7195 u16 16) u80 80),Z2239,Z2239⟩,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4984 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1655 u80 80),Z6432,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z7455 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1145,Z5737,Z1145,Z1145⟩,⟨Z1865,Z6666,Z1865,Z1865⟩,⟨(R u62 (R u38 Z2742 38) 62),(R Z7666 u64 64),(R u62 (R u38 Z2742 38) 62),(R u62 (R u38 Z2742 38) 62)⟩⟩,⟨⟨(R u103 Z336 103),Z4210,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1321,(R Z6098 u64 64),Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z6863,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u62 Z2965 62)⟩,⟨⟨(R Z508 u76 76),Z4819,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1497 93),(R (R Z6313 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 Z2282 124),(R (R Z7398 u16 16) u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R u120 Z3299 120)⟩,⟨⟨(R u27 Z953 27),(R (R Z5042 u12 12) u76 76),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1753,Z6470,Z1753,Z1753⟩,⟨(R u49 Z2505 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1003 20),Z5156,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u103 Z1810 103),Z6533,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2527 49),Z7515,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,Z4022,Z194,Z194⟩,⟨Z1181,Z5984,Z1181,Z1181⟩,⟨(R (R u38 Z1946 38) u46 46),(R (R Z6786 u16 16) u80 80),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u120 Z2822 120),(R Z7753 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4384,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1356,Z6182,Z1356,Z1356⟩,⟨Z2184,(R Z6958 u64 64),Z2184,Z2184⟩,(R Z3051 u91 91)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4916 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1552 u126 126),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2328 109),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),Z5292,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,Z6564,Z1832,Z1832⟩,⟨(R u49 Z2579 49),Z7571,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z275,(R (R Z4083 u12 12) u76 76),Z275,Z275⟩,⟨(R u20 Z1206 20),Z6022,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2022 103),(R Z6817 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u120 Z2877 120)⟩,⟨⟨Z402,(R (R Z4736 u12 12) u76 76),Z402,Z402⟩,⟨Z1413,(R (R Z6233 u16 16) u80 80),Z1413,Z1413⟩,⟨Z2220,(R (R Z7080 u16 16) u80 80),Z2220,Z2220⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z746 u16 16),(R (R Z4960 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1594 93),Z6406,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7439 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3455⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,⟨Z1124,Z5535,Z1124,Z1124⟩,⟨Z1853,Z6632,Z1853,Z1853⟩,⟨Z2628,Z7633,Z2628,Z2628⟩⟩,⟨⟨Z314,Z4130,Z314,Z314⟩,⟨(R u120 Z1247 120),Z6062,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6840,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,(R u49 Z2895 49)⟩,⟨⟨Z476,Z4773,Z476,Z476⟩,⟨(R u93 Z1485 93),(R (R Z6293 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2243,Z7249,Z2243,Z2243⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5002 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6444,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2472,(R (R Z7462 u16 16) u80 80),Z2472,Z2472⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1149,Z5842,Z1149,Z1149⟩,⟨Z1869,Z6680,Z1869,Z1869⟩,⟨(R u62 (R u38 Z2754 38) 62),Z7674,(R u62 (R u38 Z2754 38) 62),(R u62 (R u38 Z2754 38) 62)⟩⟩,⟨⟨Z343,Z4229,Z343,Z343⟩,⟨Z1329,Z6118,Z1329,Z1329⟩,⟨Z2136,Z6871,Z2136,Z2136⟩,(R u124 Z2986 124)⟩,⟨⟨(R u27 Z524 27),Z4849,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u29 Z1501 29),(R (R Z6318 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2305 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u120 Z3310 120)⟩,⟨⟨(R Z985 u84 84),Z5062,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1760 u102 102),Z6480,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2509 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1007 20),Z5212,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1820,Z6541,Z1820,Z1820⟩,⟨(R u113 Z2551 113),Z7529,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4051 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1191,Z5992,Z1191,Z1191⟩,⟨(R u103 Z2004 103),Z6793,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2830 103),(R Z7775 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z379 u16 16),Z4531,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u27 Z1363 27),Z6192,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2188,(R Z7026 u64 64),Z2188,Z2188⟩,(R u124 Z3084 124)⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z4924 u12 12) u76 76),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1556 29),Z6358,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z7426 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3765,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z5420,Z1095,Z1095⟩,⟨Z1836,Z6576,Z1836,Z1836⟩,⟨(R u49 Z2591 49),Z7581,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z285,(R (R Z4096 u12 12) u76 76),Z285,Z285⟩,⟨(R u20 Z1213 20),Z6030,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u103 Z2026 103),Z6821,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u120 Z2881 120)⟩,⟨⟨Z406,(R (R Z4741 u12 12) u76 76),Z406,Z406⟩,⟨(R u20 Z1424 20),Z6244,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2225,Z7107,Z2225,Z2225⟩,(R u124 Z3100 124)⟩,⟨⟨Z767,(R (R Z4968 u12 12) u76 76),Z767,Z767⟩,⟨(R Z1627 u16 16),Z6414,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7444 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3848,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1133,Z5571,Z1133,Z1133⟩,⟨Z1857,Z6644,Z1857,Z1857⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7637,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R Z326 u39 39),Z4152,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u93 Z1286 93),Z6076,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2074,Z6848,Z2074,Z2074⟩,(R u113 Z2927 113)⟩,⟨⟨Z492,Z4799,Z492,Z492⟩,⟨(R u93 Z1489 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z7299 u16 16) u80 80),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3259⟩,⟨⟨Z926,(R (R Z5011 u12 12) u76 76),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6452,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2482,(R (R Z7466 u16 16) u80 80),Z2482,Z2482⟩,Z3589⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z1155,Z5960,Z1155,Z1155⟩,⟨(R u45 (R u38 Z1880 38) 45),(R (R Z6716 u16 16) u80 80),(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨Z2787,Z7691,Z2787,Z2787⟩⟩,⟨⟨Z347,Z4252,Z347,Z347⟩,⟨Z1336,Z6142,Z1336,Z1336⟩,⟨Z2152,(R (R Z6902 u16 16) u80 80),Z2152,Z2152⟩,(R Z2997 u126 126)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4861,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u29 Z1505 29),(R (R Z6324 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3320⟩,⟨⟨(R u20 Z991 20),Z5092,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1765,(R Z6492 u64 64),Z1765,Z1765⟩,⟨(R u113 Z2513 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z996 20),Z5114,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1791 u39 39),Z6510,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2518 113),Z7491,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z174,Z3990,Z174,Z174⟩,⟨Z1167,(R (R Z5970 u16 16) u80 80),Z1167,Z1167⟩,⟨(R u38 Z1930 38),(R (R Z6779 u16 16) u80 80),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u120 Z2815 120),Z7735,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z359,Z4330,Z359,Z359⟩,⟨Z1347,Z6156,Z1347,Z1347⟩,⟨Z2170,(R (R Z6938 u16 16) u80 80),Z2170,Z2170⟩,(R u27 Z3017 27)⟩,⟨⟨(R Z564 u91 91),(R (R Z4906 u12 12) u76 76),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6334 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2320 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,Z5234,Z1042,Z1042⟩,⟨Z1825,Z6550,Z1825,Z1825⟩,⟨(R u113 Z2556 113),(R Z7551 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,(R (R Z4064 u12 12) u76 76),Z247,Z247⟩,⟨Z1198,Z6004,Z1198,Z1198⟩,⟨(R u103 Z2010 103),(R Z6805 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2870 120),(R Z7807 u64 64),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z389,Z4588,Z389,Z389⟩,⟨(R u27 Z1380 27),Z6210,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨Z2199,(R (R Z7071 u16 16) u80 80),Z2199,Z2199⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z719 u80 80),(R (R Z4932 u12 12) u76 76),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1567 29),Z6378,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2394 45),(R (R Z7431 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1116,Z5436,Z1116,Z1116⟩,⟨Z1845,Z6593,Z1845,Z1845⟩,⟨(R u113 Z2612 113),Z7589,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4102 u12 12) u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u120 Z1231 120),Z6048,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u38 Z2041 38),Z6827,(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u120 Z2886 120)⟩,⟨⟨(R u65 Z446 65),Z4751,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1471 29),Z6268,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2236,(R (R Z7188 u16 16) u80 80),Z2236,Z2236⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z776,(R (R Z4978 u12 12) u76 76),Z776,Z776⟩,⟨Z1650,Z6426,Z1650,Z1650⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1142,Z5712,Z1142,Z1142⟩,⟨Z1862,Z6656,Z1862,Z1862⟩,⟨(R u113 Z2720 113),(R Z7651 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4198,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1310,Z6086,Z1310,Z1310⟩,⟨(R u109 Z2110 109),Z6857,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u62 Z2952 62)⟩,⟨⟨Z505,Z4813,Z505,Z505⟩,⟨(R u93 Z1494 93),(R (R Z6309 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 Z2274 124),Z7314,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z933 u84 84),(R (R Z5036 u12 12) u76 76),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u38 Z1723 38),Z6462,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2487 u80 80),(R (R Z7471 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1000 20),Z5142,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1800,Z6524,Z1800,Z1800⟩,⟨(R u49 Z2524 49),Z7505,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4010,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1177,Z5978,Z1177,Z1177⟩,⟨(R u38 Z1940 38),(R (R Z6783 u16 16) u80 80),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7743,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z366,Z4368,Z366,Z366⟩,⟨Z1353,(R (R Z6174 u16 16) u80 80),Z1353,Z1353⟩,⟨Z2180,(R (R Z6944 u16 16) u80 80),Z2180,Z2180⟩,(R u124 Z3030 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4911 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3337⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨Z1065,Z5267,Z1065,Z1065⟩,⟨Z1829,Z6560,Z1829,Z1829⟩,⟨Z2575,Z7567,Z2575,Z2575⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4077 u12 12) u76 76),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u20 Z1202 20),Z6012,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2016 103),Z6810,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u120 Z2874 120)⟩,⟨⟨Z398,Z4692,Z398,Z398⟩,⟨(R u27 Z1384 27),Z6224,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨Z2212,(R (R Z7076 u16 16) u80 80),Z2212,Z2212⟩,(R u124 Z3093 124)⟩,⟨⟨Z724,(R (R Z4955 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1582 93),(R Z6398 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7436 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1120,Z5510,Z1120,Z1120⟩,⟨Z1850,Z6610,Z1850,Z1850⟩,⟨(R u113 Z2616 113),Z7612,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,(R (R Z4119 u12 12) u76 76),Z300,Z300⟩,⟨Z1241,Z6056,Z1241,Z1241⟩,⟨(R u103 Z2061 103),Z6832,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u120 Z2890 120)⟩,⟨⟨Z465,Z4769,Z465,Z465⟩,⟨(R u29 Z1477 29),Z6284,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2240,(R (R Z7200 u16 16) u80 80),Z2240,Z2240⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4985 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1656 u80 80),Z6434,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2466,(R (R Z7459 u16 16) u80 80),Z2466,Z2466⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,Z5768,Z1146,Z1146⟩,⟨Z1866,Z6668,Z1866,Z1866⟩,⟨(R u62 Z2743 62),Z7667,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z340,Z4211,Z340,Z340⟩,⟨Z1322,Z6102,Z1322,Z1322⟩,⟨(R u109 Z2122 109),(R Z6868 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z509 u76 76),Z4825,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1498 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u124 Z2285 124),(R (R Z7399 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨(R u27 Z954 27),(R (R Z5046 u12 12) u76 76),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1754,Z6472,Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1004 20),Z5177,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1815,Z6536,Z1815,Z1815⟩,⟨(R u49 Z2528 49),Z7516,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4024,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1182,Z5986,Z1182,Z1182⟩,⟨(R (R u38 Z1948 38) u46 46),(R (R Z6787 u16 16) u80 80),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z7769,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4426,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1357,Z6184,Z1357,Z1357⟩,⟨Z2185,(R Z6970 u64 64),Z2185,Z2185⟩,(R u124 Z3079 124)⟩,⟨⟨Z671,(R (R Z4920 u12 12) u76 76),Z671,Z671⟩,⟨Z1553,Z6350,Z1553,Z1553⟩,⟨(R u109 Z2356 109),(R (R Z7423 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),Z5297,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1833,(R Z6568 u64 64),Z1833,Z1833⟩,⟨(R u49 Z2586 49),Z7572,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z276,(R (R Z4084 u12 12) u76 76),Z276,Z276⟩,⟨(R u20 Z1207 20),Z6024,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u103 Z2023 103),Z6818,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u120 Z2878 120)⟩,⟨⟨(R Z403 u80 80),(R (R Z4737 u12 12) u76 76),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u27 Z1414 27),(R (R Z6234 u16 16) u80 80),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2222,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2222,Z2222⟩,(R u124 Z3097 124)⟩,⟨⟨(R Z747 u16 16),(R (R Z4961 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1595 93),Z6408,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2420 109),(R (R Z7440 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1127,Z5537,Z1127,Z1127⟩,⟨Z1854,Z6636,Z1854,Z1854⟩,⟨(R (R Z2649 u56 56) u60 60),Z7634,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z317,Z4132,Z317,Z317⟩,⟨(R Z1248 u84 84),Z6066,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u103 Z2065 103),Z6841,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u49 Z2901 49)⟩,⟨⟨Z478,Z4774,Z478,Z478⟩,⟨(R u93 Z1486 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2244,(R (R Z7293 u16 16) u80 80),Z2244,Z2244⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5005 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6446 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2473,(R (R Z7463 u16 16) u80 80),Z2473,Z2473⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1151,Z5954,Z1151,Z1151⟩,⟨Z1870,(R Z6688 u64 64),Z1870,Z1870⟩,⟨(R u120 Z2764 120),Z7675,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u103 Z344 103),Z4231,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1330,Z6122,Z1330,Z1330⟩,⟨Z2139,Z6872,Z2139,Z2139⟩,(R u124 Z2987 124)⟩,⟨⟨(R u27 Z531 27),Z4852,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u29 Z1502 29),(R (R Z6320 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z7403 u16 16) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3317⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z5067,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R Z1761 u102 102),Z6484,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2510 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3729,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1008 20),Z5216,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1821,Z6542,Z1821,Z1821⟩,⟨(R u113 Z2552 113),(R Z7530 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4055 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1193,Z5996,Z1193,Z1193⟩,⟨(R u103 Z2006 103),Z6794,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2832 103),Z7776,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z380,Z4550,Z380,Z380⟩,⟨(R u27 Z1368 27),Z6194,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2189,(R (R Z7038 u16 16) u80 80),Z2189,Z2189⟩,(R u124 Z3085 124)⟩,⟨⟨Z714,(R (R Z4926 u12 12) u76 76),Z714,Z714⟩,⟨(R u29 Z1557 29),Z6360,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2382,(R (R Z7427 u16 16) u80 80),Z2382,Z2382⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1107,Z5421,Z1107,Z1107⟩,⟨Z1837,Z6578,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z7582,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z287,(R (R Z4097 u12 12) u76 76),Z287,Z287⟩,⟨Z1215,Z6034,Z1215,Z1215⟩,⟨(R u103 Z2027 103),Z6822,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u120 Z2882 120)⟩,⟨⟨(R u1 Z408 1),(R (R Z4744 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 Z1452 124),Z6248,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2229,Z7110,Z2229,Z2229⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z771 u80 80),(R (R Z4969 u12 12) u76 76),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1628 u64 64),Z6416,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2424 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1134,Z5576,Z1134,Z1134⟩,⟨Z1858,Z6645,Z1858,Z1858⟩,⟨(R u124 Z2668 124),Z7638,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z328,Z4165,Z328,Z328⟩,⟨(R u93 Z1287 93),Z6078,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 Z2075 120),Z6849,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u113 Z2933 113)⟩,⟨⟨Z495,Z4802,Z495,Z495⟩,⟨(R u93 Z1490 93),(R (R Z6302 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z7302 u16 16) u80 80),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3260⟩,⟨⟨Z927,(R (R Z5014 u12 12) u76 76),Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6454,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2483 u80 80),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3591⟩⟩,⟨⟨⟨Z148,Z3886,Z148,Z148⟩,⟨Z1158,Z5962,Z1158,Z1158⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6733 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2802,Z7699,Z2802,Z2802⟩⟩,⟨⟨Z353,Z4314,Z353,Z353⟩,⟨Z1341,Z6144,Z1341,Z1341⟩,⟨Z2156,Z6904,Z2156,Z2156⟩,Z2999⟩,⟨⟨(R Z560 u76 76),Z4867,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1506 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2316 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3321⟩,⟨⟨(R u20 Z992 20),Z5096,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1786 u39 39),Z6494,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2514 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z997 20),Z5121,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u103 Z1796 103),Z6512,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2519 113),Z7494,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3992,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1169,(R (R Z5972 u16 16) u80 80),Z1169,Z1169⟩,⟨(R u38 Z1931 38),(R (R Z6780 u16 16) u80 80),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z7740 u64 64),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z360,Z4332,Z360,Z360⟩,⟨Z1348,Z6158,Z1348,Z1348⟩,⟨Z2171,(R (R Z6939 u16 16) u80 80),Z2171,Z2171⟩,(R u27 Z3018 27)⟩,⟨⟨Z618,(R (R Z4907 u12 12) u76 76),Z618,Z618⟩,⟨(R u93 Z1527 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2321 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),Z5236,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,Z6552,Z1826,Z1826⟩,⟨(R u113 Z2557 113),Z7555,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4065 u12 12) u76 76),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1199,Z6006,Z1199,Z1199⟩,⟨(R u103 Z2012 103),Z6806,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 Z2871 120),(R Z7836 u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z391,Z4649,Z391,Z391⟩,⟨(R u27 Z1381 27),Z6212,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨Z2209,(R (R Z7072 u16 16) u80 80),Z2209,Z2209⟩,(R u124 Z3090 124)⟩,⟨⟨(R Z720 u80 80),(R (R Z4936 u12 12) u76 76),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1568 29),Z6382,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2395 45),(R (R Z7432 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1117,Z5454,Z1117,Z1117⟩,⟨Z1846,(R Z6600 u64 64),Z1846,Z1846⟩,⟨(R u113 Z2613 113),(R Z7596 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4103 u12 12) u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1235,Z6050,Z1235,Z1235⟩,⟨(R u38 Z2043 38),(R Z6828 u64 64),(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R u120 Z2887 120)⟩,⟨⟨(R u65 Z447 65),Z4758,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1473 29),Z6270,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2237,(R (R Z7190 u16 16) u80 80),Z2237,Z2237⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4980 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1653 u80 80),Z6428,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z7453 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1143,Z5716,Z1143,Z1143⟩,⟨Z1863,Z6660,Z1863,Z1863⟩,⟨Z2731,Z7654,Z2731,Z2731⟩⟩,⟨⟨Z334,Z4200,Z334,Z334⟩,⟨Z1311,Z6090,Z1311,Z1311⟩,⟨(R u109 Z2115 109),Z6858,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u62 Z2953 62)⟩,⟨⟨(R Z506 u76 76),Z4815,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1495 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 Z2276 124),Z7320,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3297 124)⟩,⟨⟨Z936,(R (R Z5037 u12 12) u76 76),Z936,Z936⟩,⟨Z1736,Z6466,Z1736,Z1736⟩,⟨(R u49 Z2497 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1001 20),Z5143,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u103 Z1808 103),Z6528,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2525 49),Z7506,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4011,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1179,Z5980,Z1179,Z1179⟩,⟨(R u38 Z1943 38),(R (R Z6784 u16 16) u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u120 Z2820 120),(R Z7747 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z369,Z4380,Z369,Z369⟩,⟨Z1354,Z6178,Z1354,Z1354⟩,⟨Z2182,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2182,Z2182⟩,(R u124 Z3031 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4914 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2325 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),Z5271,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z6561,Z1830,Z1830⟩,⟨(R u49 Z2576 49),Z7568,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4079 u12 12) u76 76),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1203,Z6016,Z1203,Z1203⟩,⟨(R u103 Z2019 103),Z6811,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u120 Z2875 120)⟩,⟨⟨(R Z400 u80 80),(R (R Z4733 u12 12) u76 76),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u27 Z1385 27),Z6226,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨Z2217,(R (R Z7077 u16 16) u80 80),Z2217,Z2217⟩,(R u124 Z3094 124)⟩,⟨⟨Z741,(R (R Z4956 u12 12) u76 76),Z741,Z741⟩,⟨(R u93 Z1583 93),Z6402,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2411 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1121,Z5520,Z1121,Z1121⟩,⟨Z1851,Z6614,Z1851,Z1851⟩,⟨(R u113 Z2617 113),(R Z7617 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z306,(R (R Z4120 u12 12) u76 76),Z306,Z306⟩,⟨(R u120 Z1242 120),Z6058,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6833,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R u120 Z2891 120)⟩,⟨⟨Z466,Z4770,Z466,Z466⟩,⟨(R (R u29 Z1483 29) u61 61),Z6286,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2241,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2241,Z2241⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4986 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1657 u80 80),Z6436,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2467,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2467,Z2467⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1147,Z5773,Z1147,Z1147⟩,⟨Z1867,(R Z6672 u64 64),Z1867,Z1867⟩,⟨(R u62 (R u38 Z2751 38) 62),(R Z7672 u64 64),(R u62 (R u38 Z2751 38) 62),(R u62 (R u38 Z2751 38) 62)⟩⟩,⟨⟨(R u103 Z341 103),Z4216,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1323,(R (R Z6110 u16 16) u80 80),Z1323,Z1323⟩,⟨(R u109 Z2128 109),Z6869,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z511 u76 76),Z4827,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1499 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2290 u76 76),(R (R Z7400 u16 16) u80 80),(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R (R Z5050 u12 12) u76 76),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1758,Z6474,Z1758,Z1758⟩,⟨(R u113 Z2507 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1005 20),Z5208,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1818,Z6538,Z1818,Z1818⟩,⟨(R u49 Z2530 49),Z7522,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4047,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1186,Z5988,Z1186,Z1186⟩,⟨(R (R u38 Z1949 38) u46 46),(R (R Z6791 u16 16) u80 80),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u103 Z2827 103),Z7770,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z377 u16 16),Z4513,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1358,Z6186,Z1358,Z1358⟩,⟨Z2186,(R Z7008 u64 64),Z2186,Z2186⟩,(R u124 Z3082 124)⟩,⟨⟨(R Z692 u16 16),(R (R Z4922 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 (R u27 Z1554 27) 29),Z6354,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u109 Z2359 109),(R (R Z7424 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),Z5302,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,Z6572,Z1834,Z1834⟩,⟨(R u49 Z2587 49),(R Z7577 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z281,(R (R Z4094 u12 12) u76 76),Z281,Z281⟩,⟨Z1209,(R Z6026 u64 64),Z1209,Z1209⟩,⟨(R u103 Z2024 103),Z6819,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u120 Z2879 120)⟩,⟨⟨(R Z404 u80 80),(R (R Z4738 u12 12) u76 76),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u27 (R u20 Z1415 20) 27),(R (R Z6236 u16 16) u80 80),(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,⟨Z2223,Z7095,Z2223,Z2223⟩,(R u124 Z3098 124)⟩,⟨⟨(R Z748 u16 16),(R (R Z4965 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1604 u91 91),Z6410,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u109 Z2421 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1128,Z5541,Z1128,Z1128⟩,⟨Z1855,Z6640,Z1855,Z1855⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7635,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R Z322 u39 39),Z4134,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1254,Z6070,Z1254,Z1254⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6842,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,(R u49 Z2907 49)⟩,⟨⟨(R Z483 u12 12),Z4777,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1487 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2247,(R (R Z7295 u16 16) u80 80),Z2247,Z2247⟩,(R Z3237 u61 61)⟩,⟨⟨Z883,(R (R Z5006 u12 12) u76 76),Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6448 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2475,(R (R Z7464 u16 16) u80 80),Z2475,Z2475⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1152,Z5956,Z1152,Z1152⟩,⟨Z1871,Z6692,Z1871,Z1871⟩,⟨(R u120 Z2773 120),Z7676,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u103 Z345 103),Z4232,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1332,Z6130,Z1332,Z1332⟩,⟨Z2150,(R Z6873 u64 64),Z2150,Z2150⟩,(R u124 Z2988 124)⟩,⟨⟨Z551,Z4853,Z551,Z551⟩,⟨(R u29 Z1503 29),(R (R Z6321 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2313 109),(R (R Z7404 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3318⟩,⟨⟨(R Z988 u91 91),Z5068,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1762,Z6488,Z1762,Z1762⟩,⟨(R u113 Z2511 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3730,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1009 20),Z5217,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1822,Z6544,Z1822,Z1822⟩,⟨(R u113 Z2553 113),Z7533,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4056 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1195,Z5998,Z1195,Z1195⟩,⟨(R u103 Z2007 103),Z6795,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2833 103),(R Z7781 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z382,Z4564,Z382,Z382⟩,⟨(R u27 Z1370 27),Z6196,(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨Z2192,(R (R Z7068 u16 16) u80 80),Z2192,Z2192⟩,(R u124 Z3086 124)⟩,⟨⟨Z715,(R (R Z4927 u12 12) u76 76),Z715,Z715⟩,⟨(R u29 (R u27 Z1564 27) 29),Z6362,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u45 Z2383 45),(R (R Z7428 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,Z5426,Z1108,Z1108⟩,⟨Z1838,Z6580,Z1838,Z1838⟩,⟨(R u113 Z2603 113),Z7583,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z290,(R (R Z4099 u12 12) u76 76),Z290,Z290⟩,⟨(R u20 Z1218 20),Z6036,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 Z2028 103),Z6823,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u120 Z2883 120)⟩,⟨⟨(R u1 Z421 1),(R (R Z4745 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u91 91),Z6254,(R (R (R Z1460 u76 76) u84 84) u91 91),(R (R (R Z1460 u76 76) u84 84) u91 91)⟩,⟨Z2230,Z7112,Z2230,Z2230⟩,(R u124 Z3103 124)⟩,⟨⟨(R Z772 u80 80),(R (R Z4972 u12 12) u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6418,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2435,(R (R Z7446 u16 16) u80 80),Z2435,Z2435⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1137,Z5607,Z1137,Z1137⟩,⟨Z1859,Z6648,Z1859,Z1859⟩,⟨(R u124 (R u120 Z2671 120) 124),Z7639,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z329,Z4188,Z329,Z329⟩,⟨(R u93 Z1299 93),Z6080,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 Z2076 120),Z6850,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u113 Z2939 113)⟩,⟨⟨Z502,Z4803,Z502,Z502⟩,⟨(R u93 Z1491 93),(R (R Z6304 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2269,(R (R Z7305 u16 16) u80 80),Z2269,Z2269⟩,Z3261⟩,⟨⟨(R Z930 u84 84),(R (R Z5015 u12 12) u76 76),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6456,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2484 u80 80),(R (R Z7468 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3594⟩⟩,⟨⟨⟨(R u20 Z153 20),(R (R Z3975 u12 12) u76 76),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1160,Z5964,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6736,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2805,Z7712,Z2805,Z2805⟩⟩,⟨⟨Z354,Z4316,Z354,Z354⟩,⟨Z1342,Z6146,Z1342,Z1342⟩,⟨(R Z2157 u46 46),(R (R Z6932 u16 16) u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3011⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z4883,(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z6328 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2317 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3323⟩,⟨⟨(R u20 Z993 20),Z5097,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1787 u39 39),Z6496,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2515 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28225 ok28225)
