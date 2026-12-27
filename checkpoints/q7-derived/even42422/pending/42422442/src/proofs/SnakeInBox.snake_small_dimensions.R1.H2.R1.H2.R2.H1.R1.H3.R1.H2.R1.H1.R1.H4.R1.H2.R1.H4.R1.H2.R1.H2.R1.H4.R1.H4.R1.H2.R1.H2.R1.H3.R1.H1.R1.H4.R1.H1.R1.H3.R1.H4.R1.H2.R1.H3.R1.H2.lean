import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s24326 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9150359765465805717532) (lf 90119) (lf 90119)) (node (lf 130303739076749) (lf 738675560435449868) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610110881943) (lf 16375513136) (lf 122610110881943) (lf 122610110881943)) (lf 1153061708850118878)) (node (node (lf 11476787339) (lf 7527091329569755938856) (lf 11476787339) (lf 11476787339)) (node (lf 11437512784544503480342) (lf 129752774836272) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1876131) (lf 8781695128555888640080) (lf 1876131) (lf 1876131)) (lf 3522863)) (node (node (lf 1237015) (lf 7527082325669036064814) (lf 1237015) (lf 1237015)) (node (lf 17114325167) (lf 8560181037701221892104) (lf 17114325167) (lf 17114325167)) (lf 15772246187) (lf 3449251)) (node (node (lf 8412490009117514285188) (lf 9150449851752004452406) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128656552321162) (lf 7969930269934786052116) (lf 128656552321162) (lf 128656552321162)) (lf 16712114357) (lf 1008901980485607470))) (node (node (node (lf 2483101701) (lf 8264952078723155656732) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 891797947900542990) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120901719) (lf 1108004263508508720) (lf 8120901719) (lf 8120901719)) (lf 3195139)) (node (node (lf 112710479093899) (lf 9150593959243499175976) (lf 112710479093899) (lf 112710479093899)) (node (lf 516147) (lf 972886381565771846) (lf 516147) (lf 516147)) (lf 15638241445) (lf 3408193)) (node (node (lf 1543675913) (lf 9150449847353957941294) (lf 1543675913) (lf 1543675913)) (node (lf 1646725) (lf 9395634188) (lf 1646725) (lf 1646725)) (lf 8523735087) (lf 774704902311346204)) (node (node (lf 8486322024707362447522) (lf 7527172407557188288576) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906480269) (lf 127553416003606) (lf 15906480269) (lf 15906480269)) (lf 136905775440087) (lf 918834384642531382))) (node (node (node (lf 2617319431) (lf 7896107269240841109532) (lf 2617319431) (lf 2617319431)) (node (lf 3691421747) (lf 10403102742) (lf 3691421747) (lf 3691421747)) (node (lf 1558312547454173258) (lf 127557845188696) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 3195149)) (node (node (lf 11745222795) (lf 9150395803058917769260) (lf 11745222795) (lf 11745222795)) (node (lf 1548349) (lf 140751985139800) (lf 1548349) (lf 1548349)) (lf 16040927463) (lf 3359055)) (node (node (lf 4228046863) (lf 9372062977818008420398) (lf 4228046863) (lf 4228046863)) (node (lf 48933703852103) (lf 7674521152677973508110) (lf 48933703852103) (lf 48933703852103)) (lf 7315726417) (lf 819747494782369827)) (node (node (lf 128104447402149) (lf 9150503904843137646664) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436448841) (lf 972867685371478052) (lf 5436448841) (lf 5436448841)) (lf 66528440393833) (lf 918844280247222339))) (node (node (node (lf 13356032135) (lf 7084324435803647606824) (lf 13356032135) (lf 13356032135)) (node (lf 11363716799950764670996) (lf 91269867372582) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1585320401323098192) (lf 9076734941847163109446) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3473695)) (node (node (lf 12013723795) (lf 7896107278036934131756) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 90169080578056) (lf 1564735) (lf 1564735)) (lf 136904835915945) (lf 3490145)) (node (node (lf 1466531) (lf 9150485879449511854132) (lf 1466531) (lf 1466531)) (node (lf 128107132035271) (lf 135249460641806) (lf 128107132035271) (lf 128107132035271)) (lf 2007157) (lf 900814488306475052)) (node (node (lf 8633859947400709554314) (lf 9372063005305799114848) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728661) (lf 1107976775717486630) (lf 1728661) (lf 1728661)) (lf 1007723) (lf 1144050655733727352)))) (node (node (node (node (lf 1204357) (lf 7084333436405832597532) (lf 1204357) (lf 1204357)) (node (lf 1062944631225090188) (lf 891797947766325260) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122609976533143) (lf 972886377069330480) (lf 122609976533143) (lf 122609976533143)) (lf 1148553160883421374)) (node (node (lf 1155085) (lf 7896071247040891846696) (lf 1155085) (lf 1155085)) (node (lf 135802505322647) (lf 13288824902) (lf 135802505322647) (lf 135802505322647)) (node (lf 1990891) (lf 8707908156658962727000) (lf 1990891) (lf 1990891)) (lf 3506485)) (node (node (lf 712727) (lf 9371756733043346669614) (lf 712727) (lf 712727)) (node (lf 175926223028284) (lf 1153035862943596552) (lf 175926223028284) (lf 175926223028284)) (lf 7315693613) (lf 3219847)) (node (node (lf 30239724216359) (lf 8265042165009354391606) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249052440094493458444) (lf 747680004737122326) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16443547829) (lf 819754099167117364))) (node (node (node (lf 10000343173) (lf 7379517370382741323804) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664260750) (lf 1062934733740933134) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120901705) (lf 1108016358136594480) (lf 8120901705) (lf 8120901705)) (lf 3326211)) (node (node (lf 13758472325) (lf 7084333445201925619756) (lf 13758472325) (lf 13758472325)) (node (lf 11585104751533025017898) (lf 1107994370387132486) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 2007269) (lf 3522881)) (node (node (lf 153933104447496) (lf 8265042160611307880494) (lf 153933104447496) (lf 153933104447496)) (node (lf 1630279) (lf 114358605185036) (lf 1630279) (lf 1630279)) (lf 140203773452463) (lf 819744752848519196)) (node (node (lf 1384489) (lf 9371846814931498893376) (lf 1384489) (lf 1384489)) (node (lf 7449747471) (lf 8560181045397803286550) (lf 7449747471) (lf 7449747471)) (lf 140204310421687) (lf 1008906378532118582))) (node (node (node (lf 2617434119) (lf 7896125283639350624284) (lf 2617434119) (lf 2617434119)) (node (lf 12282388627) (lf 1071941933532561430) (lf 12282388627) (lf 12282388627)) (node (lf 1728715) (lf 17181638744) (lf 1728715) (lf 1728715)) (lf 3424537)) (node (node (lf 1171597) (lf 7527091331768779194412) (lf 1171597) (lf 1171597)) (node (lf 4094074925) (lf 1099005862830047336) (lf 4094074925) (lf 4094074925)) (lf 16577847527) (lf 3408215)) (node (node (lf 19193643022) (lf 8264961099116549947444) (lf 19193643022) (lf 19193643022)) (node (lf 48933166964745) (lf 90169483231246) (lf 48933166964745) (lf 48933166964745)) (lf 1657385143260479568) (lf 918826693899681832)) (node (node (lf 127554691580068) (lf 9150593976835685220424) (lf 127554691580068) (lf 127554691580068)) (node (lf 15101206733) (lf 114360215797796) (lf 15101206733) (lf 15101206733)) (lf 1693419988264583256) (lf 1008916274136809539))) (node (node (node (lf 4899282953) (lf 9371720700947792756776) (lf 4899282953) (lf 4899282953)) (node (lf 846776247694688404) (lf 972868789379727398) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101321433) (lf 8781623065464292442182) (lf 15101321433) (lf 15101321433)) (lf 3195173)) (node (node (lf 3556941843) (lf 8265060173910305767468) (lf 3556941843) (lf 3556941843)) (node (lf 8523358271) (lf 936823494652854280) (lf 8523358271) (lf 8523358271)) (lf 136904835670185) (lf 3178857)) (node (node (lf 88255274378863047984037892) (lf 9150503893848021368884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638077641) (lf 8781623034677966864398) (lf 15638077641) (lf 15638077641)) (lf 1675403390463279156) (lf 963864884029186092)) (node (node (lf 24741897609229) (lf 85221278351368) (lf 24741897609229) (lf 24741897609229)) (node (lf 2007189) (lf 118758396592166) (lf 2007189) (lf 2007189)) (lf 140753864851644) (lf 7379454319987958022172)))) (node (node (node (node (lf 1335431) (lf 8264925057125391384604) (lf 1335431) (lf 1335431)) (node (lf 26941189316623) (lf 1062934733606715404) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798002144061571222) (lf 972891874627551280) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304358969569)) (node (node (lf 42333143932933) (lf 9150485872852442087464) (lf 42333143932933) (lf 42333143932933)) (node (lf 1107989974220161174) (lf 15838961772) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7852597349) (lf 1153051261475323992) (lf 7852597349) (lf 7852597349)) (lf 3424567)) (node (node (lf 5838921751) (lf 7896026214343152943150) (lf 5838921751) (lf 5838921751)) (node (lf 17248559295) (lf 1153040260990173192) (lf 17248559295) (lf 17248559295)) (lf 15906676941) (lf 3408255)) (node (node (lf 88859811120685952352403462) (lf 9150503894947532996662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124504285802504204) (lf 891795194289455126) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 66528440148023) (lf 1116991674574110772))) (node (node (node (lf 11074117765) (lf 9150404801462079504412) (lf 11074117765) (lf 11074117765)) (node (lf 3288719405) (lf 738675560972320788) (lf 3288719405) (lf 3288719405)) (node (lf 123709622509769) (lf 118760544075846) (lf 123709622509769) (lf 123709622509769)) (lf 3547567)) (node (node (lf 95118293049477) (lf 8264925065921484406828) (lf 95118293049477) (lf 95118293049477)) (node (lf 1548443) (lf 1044949471014486096) (lf 1548443) (lf 1548443)) (lf 7986815079) (lf 3293511)) (node (node (lf 1286299) (lf 8265060175009817395246) (lf 1286299) (lf 1286299)) (node (lf 127007083520135) (lf 8707754992490189996044) (lf 127007083520135) (lf 127007083520135)) (lf 139654017663150) (lf 918820090991370268)) (node (node (lf 26940786663433) (lf 9371864829330008408128) (lf 26940786663433) (lf 26940786663433)) (node (lf 1504262754050588686) (lf 1153035863883120662) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 140204310192311) (lf 1144014369366499382))) (node (node (node (lf 10134560903) (lf 8265105201110486532124) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 90170355744804) (lf 1482805) (lf 1482805)) (node (lf 6510321741) (lf 135255500439656) (lf 6510321741) (lf 6510321741)) (lf 3391773)) (node (node (lf 1155209) (lf 9371765739143089799212) (lf 1155209) (lf 1155209)) (node (lf 12953559213) (lf 7969624018563054534664) (lf 12953559213) (lf 12953559213)) (lf 16577781927) (lf 3359067)) (node (node (lf 1843393) (lf 7527136372163099492404) (lf 1843393) (lf 1843393)) (node (lf 57729796874249) (lf 7969741115451901263886) (lf 57729796874249) (lf 57729796874249)) (lf 1657385142991847472) (lf 1008898686447255592)) (node (node (lf 1400875) (lf 9150548943038434689100) (lf 1400875) (lf 1400875)) (node (lf 1761491) (lf 135250937036836) (lf 1761491) (lf 1761491)) (lf 141303956300009) (lf 1008918473160097859))) (node (node (node (lf 11342520453) (lf 7895990182247599030312) (lf 11342520453) (lf 11342520453)) (node (lf 9002857884217955877012) (lf 1107976778201088038) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17248821465) (lf 1153051260267364422) (lf 17248821465) (lf 17248821465)) (lf 3211559)) (node (node (lf 99516339626131) (lf 9150548925446248644652) (lf 99516339626131) (lf 99516339626131)) (node (lf 516143) (lf 108860778528776) (lf 516143) (lf 516143)) (lf 9150634525732254580904) (lf 3375473)) (node (node (lf 125905692598437) (lf 9371909858729212428340) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012041) (lf 7674521155976508391444) (lf 15638012041) (lf 15638012041)) (lf 2007283) (lf 1144008871808360492)) (node (node (lf 59926403915789) (lf 972862740790706184) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106488855) (lf 8781587019075087368230) (lf 48934106488855) (lf 48934106488855)) (lf 2089087) (lf 6420241642551826022428)))) (node (node (node (node (lf 729663413244969092) (lf 7084360458003596869660) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 61026049777679) (lf 738675560569667598) (lf 61026049777679) (lf 61026049777679)) (node (lf 1777753) (lf 140751447654448) (lf 1777753) (lf 1777753)) (lf 17249018049)) (node (node (lf 9887797121270128132100) (lf 9150503887250951602216) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 516157) (lf 2097307) (lf 516157) (lf 516157)) (node (lf 7852564517) (lf 1153052362060709992) (lf 7852564517) (lf 7852564517)) (lf 3506491)) (node (node (lf 117657878806662) (lf 7379562416274619760686) (lf 117657878806662) (lf 117657878806662)) (node (lf 680003) (lf 82472767504396) (lf 680003) (lf 680003)) (lf 1957999) (lf 3539327)) (node (node (lf 127005875314855) (lf 9371909859828724056118) (lf 127005875314855) (lf 127005875314855)) (node (lf 130305886871693) (lf 1107967979624464406) (lf 130305886871693) (lf 130305886871693)) (lf 136905775538359) (lf 1144013269854871604))) (node (node (node (lf 1351813) (lf 7896071240443822080028) (lf 1351813) (lf 1351813)) (node (lf 3288703017) (lf 1044920335634071572) (lf 3288703017) (lf 3288703017)) (node (lf 761939) (lf 129756331606096) (lf 761939) (lf 761939)) (lf 3227913)) (node (node (lf 1171471) (lf 7379508371979579588652) (lf 1171471) (lf 1171471)) (node (lf 1466539) (lf 1107999867945271376) (lf 1466539) (lf 1466539)) (lf 7449927719) (lf 3539273)) (node (node (lf 1279055281468375052) (lf 9150548926545760272430) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 126457260597382) (lf 8707836057283482812428) (lf 126457260597382) (lf 126457260597382)) (lf 7449976881) (lf 1144000075715076124)) (node (node (lf 57727649128485) (lf 9150593972437638709312) (lf 57727649128485) (lf 57727649128485)) (node (lf 663629) (lf 1153049058022850582) (lf 663629) (lf 663629)) (lf 9372063017957968232630) (lf 1008911876090257472))) (node (node (node (lf 11208351879) (lf 9371954881531346681884) (lf 11208351879) (lf 11208351879)) (node (lf 11363464594523139899412) (lf 1044925283906158628) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 17114603743) (lf 135256305746036) (lf 17114603743) (lf 17114603743)) (lf 3522845)) (node (node (lf 1204243) (lf 8265006130714777223212) (lf 1204243) (lf 1204243)) (node (lf 1548469) (lf 82472499068936) (lf 1548469) (lf 1548469)) (lf 8121032777) (lf 3375457)) (node (node (lf 417827) (lf 9371810779537410097204) (lf 417827) (lf 417827)) (node (lf 14564270279) (lf 140747018207246) (lf 14564270279) (lf 14564270279)) (lf 16443662515) (lf 810742501865848876)) (node (node (lf 15772000427) (lf 9372062994310682837068) (lf 15772000427) (lf 15772000427)) (node (lf 14430134419) (lf 8781695104366632828964) (lf 14430134419) (lf 14430134419)) (lf 141303956185305) (lf 1117010363385823299))) (node (node (node (lf 1006739467) (lf 7084360464600666636328) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 108862053597232) (lf 65424633159703) (lf 65424633159703)) (node (lf 106994141370981130044981282) (lf 8781623070961850581072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506477)) (node (node (lf 10537312389) (lf 9372062976718496792620) (lf 10537312389) (lf 10537312389)) (node (lf 12953575599) (lf 130851011411976) (lf 12953575599) (lf 12953575599)) (lf 16040960235) (lf 3195253)) (node (node (lf 125906229502117) (lf 7379562420672666271798) (lf 125906229502117) (lf 125906229502117)) (node (lf 630859) (lf 118757188632596) (lf 630859) (lf 630859)) (lf 2040053) (lf 864786790463569966)) (node (node (lf 90673421238059478307602444) (lf 140747891343368) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12617969311018801217558) (lf 14496235568) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 14093884496544902529086) (lf 7379472334386467536924))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9371720694350722990108) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812884109) (lf 747682759690207244) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311441649815) (lf 16509747248) (lf 119311441649815) (lf 119311441649815)) (lf 1153061708850118846)) (node (node (lf 13624270987) (lf 7896026211044618059816) (lf 13624270987) (lf 13624270987)) (node (lf 100617327796375) (lf 130852286480432) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925351) (lf 1153049061915164752) (lf 1925351) (lf 1925351)) (lf 3375413)) (node (node (lf 188435) (lf 7896017207143898185774) (lf 188435) (lf 188435)) (node (lf 1581121) (lf 1153030365385375752) (lf 1581121) (lf 1581121)) (lf 1071986469458493610) (lf 3506553)) (node (node (lf 8412526037914533249156) (lf 9371810780636921724982) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 1153035863748902932) (lf 1679437) (lf 1679437)) (lf 2007269) (lf 1116988376039227438))) (node (node (node (lf 1409392645) (lf 9150395794262824747036) (lf 1409392645) (lf 1409392645)) (node (lf 855780147877691534) (lf 936833944174329870) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526963769417) (lf 140751984590896) (lf 66526963769417) (lf 66526963769417)) (lf 3219847)) (node (node (lf 112711552835723) (lf 9371954888128416448552) (lf 112711552835723) (lf 112711552835723)) (node (lf 516139) (lf 1044943975603830854) (lf 516139) (lf 516139)) (lf 16443613413) (lf 3440961)) (node (node (lf 5972877333) (lf 9371810776238875213870) (lf 5972877333) (lf 5972877333)) (node (lf 1876173) (lf 891789696731316236) (lf 1876173) (lf 1876173)) (lf 909359) (lf 783715955829489692)) (node (node (lf 8486285992611741450374) (lf 7896107289032050409536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062963875027697804) (lf 135249997512726) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 136905775440055) (lf 963870381587324982))) (node (node (node (lf 4764803079) (lf 8265042150715703230492) (lf 4764803079) (lf 4764803079)) (node (lf 12282405043) (lf 891797948437413910) (lf 12282405043) (lf 12282405043)) (node (lf 1827027) (lf 130856380121176) (lf 1827027) (lf 1827027)) (lf 3244301)) (node (node (lf 11745222791) (lf 9371756731943835041836) (lf 11745222791) (lf 11745222791)) (node (lf 4362575925) (lf 140751984877656) (lf 4362575925) (lf 4362575925)) (lf 16577798375) (lf 3457359)) (node (node (lf 157234323701774) (lf 7084369478396991160372) (lf 157234323701774) (lf 157234323701774)) (node (lf 57729796874311) (lf 8781325797102559870990) (lf 57729796874311) (lf 57729796874311)) (lf 7315726385) (lf 819747502097350696)) (node (node (lf 128104447402121) (lf 9371864833728054919240) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223437) (lf 1044925280483147812) (lf 6510223437) (lf 6510223437)) (lf 66528440393817) (lf 963880282359513160))) (node (node (node (lf 7305658333200028598407) (lf 7527046293573482151976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517816152213) (lf 11141341222) (lf 99517816152213) (lf 99517816152213)) (node (lf 193520556802136) (lf 1153035867104346182) (lf 193520556802136) (lf 193520556802136)) (lf 3490079)) (node (node (lf 7748434236364146507923) (lf 9150485875051465343020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592311) (lf 91268592222216) (lf 4362592311) (lf 4362592311)) (lf 128108608430249) (lf 3514795)) (node (node (lf 1351717) (lf 9371846808334429126708) (lf 1351717) (lf 1351717)) (node (lf 128107668906183) (lf 7969885230639977381902) (lf 128107668906183) (lf 128107668906183)) (lf 66528306159669) (lf 918828892922937388)) (node (node (lf 1417261) (lf 698134917183275016) (lf 1417261) (lf 1417261)) (node (lf 2007257) (lf 140748628820006) (lf 2007257) (lf 2007257)) (lf 17248985325) (lf 1144050653250650179)))) (node (node (node (node (lf 1335429) (lf 7379481341585722294300) (lf 1335429) (lf 1335429)) (node (lf 1062952877763674252) (lf 936833944040112140) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 135804116066455) (lf 1062958370958917680) (lf 135804116066455) (lf 135804116066455)) (lf 17249067257)) (node (node (lf 24740957888523) (lf 8265006128515753967656) (lf 24740957888523) (lf 24740957888523)) (node (lf 135801968320663) (lf 13959913552) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925283) (lf 8781695132953935151192) (lf 1925283) (lf 1925283)) (lf 3522869)) (node (node (lf 5838921751) (lf 7084369475098456277038) (lf 5838921751) (lf 5838921751)) (node (lf 1441187619047702576) (lf 8560262102494514708488) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7315497005) (lf 3416479)) (node (node (lf 88858040197222780681601030) (lf 9371846809433940754486) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124497688531386380) (lf 7674593214670058078230) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2023543) (lf 900818886352986164))) (node (node (node (lf 11074084997) (lf 7527091322972686172188) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664227982) (lf 1071941932995690510) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101272279) (lf 140753461166128) (lf 15101272279) (lf 15101272279)) (lf 3449251)) (node (node (lf 11611119757) (lf 7379481350381815316524) (lf 11611119757) (lf 11611119757)) (node (lf 1564861) (lf 140750777180230) (lf 1564861) (lf 1564861)) (lf 16443547813) (lf 3547567)) (node (node (lf 153937533648916) (lf 9150485876150976970798) (lf 153937533648916) (lf 153937533648916)) (node (lf 5839069255) (lf 135249326424076) (lf 5839069255) (lf 5839069255)) (lf 139654017663206) (lf 819740898585133084)) (node (node (lf 26940786663461) (lf 7896125303430559924288) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449665551) (lf 7969930271034297679894) (lf 7449665551) (lf 7449665551)) (lf 135805995245751) (lf 1116992774085738550))) (node (node (node (lf 4764917767) (lf 8265060165114212745244) (lf 4764917767) (lf 4764917767)) (node (lf 16308953267) (lf 1107970730551590934) (lf 16308953267) (lf 16308953267)) (node (lf 1728667) (lf 129757942218856) (lf 1728667) (lf 1728667)) (lf 3473689)) (node (node (lf 14026924173) (lf 7896026213243641315372) (lf 14026924173) (lf 14026924173)) (node (lf 4094074909) (lf 1108013062084804712) (lf 4094074909) (lf 4094074909)) (lf 16040911047) (lf 3424599)) (node (node (lf 157234323701774) (lf 9150404814656219037748) (lf 157234323701774) (lf 157234323701774)) (node (lf 57729259986953) (lf 8560027918612425900046) (lf 57729259986953) (lf 57729259986953)) (lf 1657385143260479536) (lf 918826688061136936)) (node (node (lf 1044928033423917192) (lf 9371954905720602493000) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15101206729) (lf 127554355527716) (lf 15101206729) (lf 15101206729)) (lf 1693419988264484952) (lf 1117002666804314179))) (node (node (node (lf 9740205152082650513412) (lf 6715398561528040243240) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1098981675319574692) (lf 1044926383417786406) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101321425) (lf 1153040265150922822) (lf 15101321425) (lf 15101321425)) (lf 3227941)) (node (node (lf 1946329093) (lf 9150503889449974857772) (lf 1946329093) (lf 1946329093)) (node (lf 4228309039) (lf 972852292208689160) (lf 4228309039) (lf 4228309039)) (lf 1117020816129425608) (lf 3211625)) (node (node (lf 88255274414891845003001860) (lf 9371864822732938641460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399305) (lf 1153049057485979662) (lf 14027399305) (lf 14027399305)) (lf 16712114419) (lf 1008900880973979692)) (node (node (lf 26941055082509) (lf 10402988040) (lf 26941055082509) (lf 26941055082509)) (node (lf 134154915823764) (lf 127554489745446) (lf 134154915823764) (lf 134154915823764)) (lf 17181868220) (lf 7527028272577902870556)))) (node (node (node (node (lf 1204363) (lf 9150368772665060474908) (lf 1204363) (lf 1204363)) (node (lf 61026184060967) (lf 1071941932861472780) (lf 61026184060967) (lf 61026184060967)) (node (lf 9076770979996205891734) (lf 1044949469739221040) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304358969537)) (node (node (lf 42334217805837) (lf 9371846801737359360040) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107986125593821334) (lf 15973179502) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7047258149) (lf 1153052360986968152) (lf 7047258149) (lf 7047258149)) (lf 3506487)) (node (node (lf 118209782145171) (lf 8264961095818015064110) (lf 118209782145171) (lf 118209782145171)) (node (lf 140750441922748) (lf 1153049057083326472) (lf 140750441922748) (lf 140750441922748)) (lf 15906676909) (lf 3441023)) (node (node (lf 100617059377319) (lf 9371864823832450269238) (lf 100617059377319) (lf 100617059377319)) (node (lf 130306155323595) (lf 936831191234248726) (lf 130306155323595) (lf 130306155323595)) (lf 69826975031351) (lf 1116991671687995444))) (node (node (node (lf 1155205) (lf 9371765730346996776988) (lf 1155205) (lf 1155205)) (node (lf 3288719401) (lf 10403086356) (lf 3288719401) (lf 3288719401)) (node (lf 136904298930391) (lf 135253218738246) (lf 136904298930391) (lf 136904298930391)) (lf 3383707)) (node (node (lf 112710479093893) (lf 9371729710346070769708) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564851) (lf 1062963871671484496) (lf 1564851) (lf 1564851)) (lf 7047274567) (lf 3342663)) (node (node (lf 1269907) (lf 9150503890549486485550) (lf 1269907) (lf 1269907)) (node (lf 127008023044231) (lf 7969930265536739541004) (lf 127008023044231) (lf 127008023044231)) (lf 139654017630382) (lf 963856087936163868)) (node (node (lf 57727649128487) (lf 8265105220901695832128) (lf 57727649128487) (lf 57727649128487)) (node (lf 1504262753647902734) (lf 8560262110191096102934) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 135805189939383) (lf 900825483422752832))) (node (node (node (lf 11208302727) (lf 9150548916650155622428) (lf 11208302727) (lf 11208302727)) (node (lf 29140480991253) (lf 11007123492) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510321693) (lf 17181769832) (lf 6510321693) (lf 6510321693)) (lf 3440925)) (node (node (lf 1712269) (lf 7379562415175108132908) (lf 1712269) (lf 1712269)) (node (lf 1581245) (lf 81372987424776) (lf 1581245) (lf 1581245)) (lf 15503777959) (lf 3391835)) (node (node (lf 15033958556) (lf 7896071253637961613364) (lf 15033958556) (lf 15033958556)) (node (lf 57730333745161) (lf 1153012773601722382) (lf 57730333745161) (lf 57730333745161)) (lf 1657384043480219696) (lf 1116985077504344104)) (node (node (lf 3154485291) (lf 9371909871923351961676) (lf 3154485291) (lf 3154485291)) (node (lf 1990867) (lf 8560181053094384680996) (lf 1990867) (lf 1990867)) (lf 136905775456473) (lf 1117004865827602499))) (node (node (node (lf 13490004101) (lf 8264925063722461151272) (lf 13490004101) (lf 13490004101)) (node (lf 1098981675319459988) (lf 140748629696550) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 17248821457) (lf 1153052359779008582) (lf 17248821457) (lf 17248821457)) (lf 3309863)) (node (node (lf 10537312403) (lf 9371909854331165917228) (lf 10537312403) (lf 10537312403)) (node (lf 8523341871) (lf 114358336749576) (lf 8523341871) (lf 8523341871)) (lf 1117020816129196200) (lf 3408241)) (node (node (lf 99517145063557) (lf 9150593965840568942644) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107668971721) (lf 9932505108) (lf 128107668971721) (lf 128107668971721)) (lf 16443662517) (lf 810743601377476654)) (node (node (lf 90673421238059478307651620) (lf 1044920334828765192) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 65426915254295) (lf 8781623047872106397734) (lf 65426915254295) (lf 65426915254295)) (lf 1720444884832141422) (lf 6641602571436743295004)))) (node (node (node (node (lf 1089541) (lf 7379508363183486566428) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122169894) (lf 747682759824424974) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 66526963769431) (lf 1044953867785797680) (lf 66526963769431) (lf 66526963769431)) (lf 17248821441)) (node (node (lf 10537246859) (lf 9371864816135868874792) (lf 10537246859) (lf 10537246859)) (node (lf 499763) (lf 2097275) (lf 499763) (lf 499763)) (node (lf 15906709733) (lf 1153052362329145452) (lf 15906709733) (lf 15906709733)) (lf 3522875)) (node (node (lf 117659959222418) (lf 7527136368864564609070) (lf 117659959222418) (lf 117659959222418)) (node (lf 1679561) (lf 7674521151578461880332) (lf 1679561) (lf 1679561)) (lf 909419) (lf 756694358065217564)) (node (node (lf 127004935774343) (lf 9150593966940080570422) (lf 127004935774343) (lf 127004935774343)) (node (lf 15906513101) (lf 108861718052886) (lf 15906513101) (lf 15906513101)) (lf 140204444672231) (lf 864791194952532022))) (node (node (node (lf 1105927) (lf 8265006121918684200988) (lf 1105927) (lf 1105927)) (node (lf 4362477613) (lf 738675561106538518) (lf 4362477613) (lf 4362477613)) (node (lf 761931) (lf 130855843250256) (lf 761931) (lf 761931)) (lf 3293449)) (node (node (lf 122891) (lf 7527082324569524437036) (lf 122891) (lf 122891)) (node (lf 1466523) (lf 1044953871208480856) (lf 1466523) (lf 1466523)) (lf 7986798663) (lf 3391821)) (node (node (lf 1279072875734867988) (lf 9371909855430677545006) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1035945575462789254) (lf 1153052355886694412) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7449944145) (lf 1144000075715338268)) (node (node (lf 57727112224777) (lf 9371954901322555981888) (lf 57727112224777) (lf 57727112224777)) (node (lf 6510223433) (lf 91270471270436) (lf 6510223433) (lf 6510223433)) (lf 9372063017957162926262) (lf 1116998268757762112))) (node (node (node (lf 13355835527) (lf 9372062967922403770396) (lf 13355835527) (lf 13355835527)) (node (lf 11363716799950764785700) (lf 1062939682415673380) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 17114587351) (lf 7969930297422576746566) (lf 17114587351) (lf 17114587351)) (lf 3359007)) (node (node (lf 1543675923) (lf 9150449846254446313516) (lf 1543675923) (lf 1543675923)) (node (lf 12684992669) (lf 7305586267904576503816) (lf 12684992669) (lf 12684992669)) (lf 8121032745) (lf 3408225)) (node (node (lf 1351843) (lf 7527172400960118521908) (lf 1351843) (lf 1351843)) (node (lf 15638012103) (lf 114358739402766) (lf 15638012103) (lf 15638012103)) (lf 16577880243) (lf 819749701120606252)) (node (node (lf 11745452171) (lf 9150593984532266614870) (lf 11745452171) (lf 11745452171)) (node (lf 16309182611) (lf 11140464678) (lf 16309182611) (lf 16309182611)) (lf 9445854497302812360920) (lf 1144031961552699459))) (node (node (node (lf 9597722763) (lf 7527082322370501181480) (lf 9597722763) (lf 9597722763)) (node (lf 11437260579116744491030) (lf 114359611818032) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1892581) (lf 9076770976141740277840) (lf 1892581) (lf 1892581)) (lf 3408175)) (node (node (lf 12147990677) (lf 6715425586424339398702) (lf 12147990677) (lf 12147990677)) (node (lf 17114341567) (lf 17180983304) (lf 17114341567) (lf 17114341567)) (lf 15906726091) (lf 3277173)) (node (node (lf 125905692565637) (lf 7527136373262611120182) (lf 125905692565637) (lf 125905692565637)) (node (lf 15772262603) (lf 130851816718356) (lf 15772262603) (lf 15772262603)) (lf 16712114357) (lf 918829992434565166)) (node (node (lf 130303739125925) (lf 698136016963354636) (lf 130303739125925) (lf 130303739125925)) (node (lf 12618104419557713788950) (lf 15570108464) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 141304358953199) (lf 7527046286976412385308))))) (node (node (node (node (node (lf 1106053) (lf 6641611578635998052380) (lf 1106053) (lf 1106053)) (node (lf 846771849111306380) (lf 85221546786828) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 135804250415255) (lf 2097200) (lf 135804250415255) (lf 135804250415255)) (lf 1153061708849987774)) (node (node (lf 13624500363) (lf 8264961092519480180776) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418983) (lf 135250333057072) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 1153051260938453072) (lf 1990887) (lf 1990887)) (lf 3391797)) (node (node (lf 188423) (lf 8264952088618760306734) (lf 188423) (lf 188423)) (node (lf 1441187619047702576) (lf 7969930263337716285448) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1941613) (lf 3539321)) (node (node (lf 8412526040113556504708) (lf 7527172402059630149686) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928820162573) (lf 1153049057888632852) (lf 59928820162573) (lf 59928820162573)) (lf 16443547829) (lf 1144009973803499566))) (node (node (node (lf 2483134469) (lf 9371756723147742019612) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664260774) (lf 972862741193359374) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510288969) (lf 140753058463792) (lf 6510288969) (lf 6510288969)) (lf 3260675)) (node (node (lf 10537246853) (lf 6641611587432091074604) (lf 10537246853) (lf 10537246853)) (node (lf 1007679) (lf 1062958374113345606) (lf 1007679) (lf 1007679)) (lf 1941733) (lf 3473729)) (node (node (lf 5972877321) (lf 7527172397661583638574) (lf 5972877321) (lf 5972877321)) (node (lf 1679493) (lf 936825693676109836) (lf 1679493) (lf 1679493)) (lf 8523735087) (lf 783712101566103580)) (node (node (lf 8486322021408760414342) (lf 8265042170506912530496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7449747527) (lf 17181098006) (lf 7449747527) (lf 7449747527)) (lf 136905775308983) (lf 1008906378532012067))) (node (node (node (lf 2617368583) (lf 9150485866255372320796) (lf 2617368583) (lf 2617368583)) (node (lf 12148170899) (lf 936833944711200790) (lf 12148170899) (lf 12148170899)) (node (lf 1827019) (lf 134154915053656) (lf 1827019) (lf 1827019)) (lf 3375385)) (node (node (lf 95667109314694) (lf 7084369473998944649260) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362575917) (lf 1062977065811017832) (lf 4362575917) (lf 4362575917)) (lf 15638257863) (lf 3539279)) (node (node (lf 19193315342) (lf 7527091336166825705524) (lf 19193315342) (lf 19193315342)) (node (lf 44535120453641) (lf 1153003977508569102) (lf 44535120453641) (lf 44535120453641)) (lf 7315529777) (lf 864783498371137576)) (node (node (lf 128104447385737) (lf 9150548940839411433544) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223433) (lf 1071946878650023972) (lf 6510223433) (lf 6510223433)) (lf 66528440295513) (lf 963880277192015939))) (node (node (node (lf 1122313) (lf 7895981175048344272936) (lf 1122313) (lf 1122313)) (node (lf 103915996881045) (lf 891803996086911014) (lf 103915996881045) (lf 103915996881045)) (node (lf 193520556802128) (lf 8560262136579375169606) (lf 193520556802128) (lf 193520556802128)) (lf 3522847)) (node (node (lf 1220629) (lf 9371846803936382615596) (lf 1220629) (lf 1220629)) (node (lf 4362592303) (lf 9127198728) (lf 4362592303) (lf 4362592303)) (lf 136904835899561) (lf 3539297)) (node (node (lf 29140078370853) (lf 7896125296833490157620) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147913) (lf 8781587005880947834894) (lf 128106595147913) (lf 128106595147913)) (lf 66528306044981) (lf 918828887084392492)) (node (node (lf 26941055131685) (lf 738675560167014408) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777813) (lf 108862791794726) (lf 1777813) (lf 1777813)) (lf 17248919741) (lf 6346436651858344083484)))) (node (node (node (node (lf 1138823) (lf 7527055294175667142684) (lf 1138823) (lf 1138823)) (node (lf 1062952877763625100) (lf 972862741059141644) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9076798002144061571270) (lf 1107994367903711280) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249067233)) (node (node (lf 42333143932939) (lf 9371810772940340330536) (lf 42333143932939) (lf 42333143932939)) (node (lf 855784546461073558) (lf 14496784472) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990819) (lf 9076843038133824847960) (lf 1990819) (lf 1990819)) (lf 3359031)) (node (node (lf 5838659603) (lf 7379517380278345973806) (lf 5838659603) (lf 5838659603)) (node (lf 175926223028272) (lf 8707836055084459556872) (lf 175926223028272) (lf 175926223028272)) (lf 15906726093) (lf 3359103)) (node (node (lf 88859811084653856798556166) (lf 7896125297933001785398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947084) (lf 8781397859094644441110) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69827109511255) (lf 963869282075697204))) (node (node (node (lf 1122437) (lf 7896026204447548293148) (lf 1122437) (lf 1122437)) (node (lf 8781505959233624260750) (lf 1107970730014720014) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384969) (lf 140753998102576) (lf 14564384969) (lf 14564384969)) (lf 3482023)) (node (node (lf 13758603405) (lf 7527055302971760164908) (lf 13758603405) (lf 13758603405)) (node (lf 1548467) (lf 972891879123910736) (lf 1548467) (lf 1548467)) (lf 1876133) (lf 3162439)) (node (node (lf 153937533648904) (lf 9371846805035894243374) (lf 153937533648904) (lf 153937533648904)) (node (lf 98531217821732469624815622) (lf 7674737324360576057356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1144045712696983726) (lf 864776894858919964)) (node (node (lf 22542605918217) (lf 8265060184905422045248) (lf 22542605918217) (lf 22542605918217)) (node (lf 1504262754050588742) (lf 8781587010278994346006) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 140204310323415) (lf 1116992771199623222))) (node (node (node (lf 4765048839) (lf 9150503880653881835548) (lf 4765048839) (lf 4765048839)) (node (lf 16308920467) (lf 140747891458070) (lf 16308920467) (lf 16308920467)) (node (lf 1663131) (lf 130857453863016) (lf 1663131) (lf 1663131)) (lf 3522841)) (node (node (lf 1171593) (lf 8264961094718503436332) (lf 1171593) (lf 1171593)) (node (lf 4094009373) (lf 1099008061853302892) (lf 4094009373) (lf 4094009373)) (lf 16040911015) (lf 3473751)) (node (node (lf 1581213) (lf 9371765743541136310324) (lf 1581213) (lf 1581213)) (node (lf 57730333810761) (lf 8781388847497343172622) (lf 57730333810761) (lf 57730333810761)) (lf 13577299093589848621104) (lf 963862690173468712)) (node (node (lf 127554691580040) (lf 9372062992111659581512) (lf 127554691580040) (lf 127554691580040)) (node (lf 123159329734856) (lf 129753378816036) (lf 123159329734856) (lf 123159329734856)) (lf 1693419988130267224) (lf 1144024264971190339))) (node (node (node (lf 11342520455) (lf 7379481348182792060968) (lf 11342520455) (lf 11342520455)) (node (lf 1098981675319574676) (lf 1062940781927301158) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 17248821471) (lf 9076843028238220197958) (lf 17248821471) (lf 17248821471)) (lf 3309861)) (node (node (lf 3557007381) (lf 9371864818334892130348) (lf 3557007381) (lf 3557007381)) (node (lf 516151) (lf 1044909887320358920) (lf 516151) (lf 516151)) (lf 1117020816129425576) (lf 3457387)) (node (node (lf 99517413531813) (lf 8265105214304626065460) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638143177) (lf 1153052356020912142) (lf 15638143177) (lf 15638143177)) (lf 16712114419) (lf 1116987276527599660)) (node (node (lf 59926672416805) (lf 891797947497889800) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761367) (lf 135251071254566) (lf 1761367) (lf 1761367)) (lf 17181802684) (lf 8264898035527627112476)))) (node (node (node (node (lf 1335435) (lf 9371729701549977747484) (lf 1335435) (lf 1335435)) (node (lf 61026184060943) (lf 1107970729880502284) (lf 61026184060943) (lf 61026184060943)) (node (lf 9076798002144061472918) (lf 1062963868517138480) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304358772929)) (node (node (lf 9887652997285959254020) (lf 7896125290236420390952) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1107989974220062870) (lf 16375832692) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7852630117) (lf 8781713156148537688168) (lf 7852630117) (lf 7852630117)) (lf 3359035)) (node (node (lf 118209782145159) (lf 9150404811357684154414) (lf 118209782145159) (lf 118209782145159)) (node (lf 581699) (lf 1153051256106614792) (lf 581699) (lf 581699)) (lf 15906480301) (lf 3473791)) (node (node (lf 96218610196615) (lf 8265105215404137693238) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906480331) (lf 972859988790083606) (lf 15906480331) (lf 15906480331)) (lf 140204444672243) (lf 1144013269854748707))) (node (node (node (lf 11074183301) (lf 7379562406379015110684) (lf 11074183301) (lf 11074183301)) (node (lf 4362477615) (lf 891797948303196180) (lf 4362477615) (lf 4362477615)) (node (lf 15101272265) (lf 118761215164496) (lf 15101272265) (lf 15101272265)) (lf 3178761)) (node (node (lf 112711552966797) (lf 6715425585324827770924) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564843) (lf 1071971070926241872) (lf 1564843) (lf 1564843)) (lf 7047274535) (lf 3375433)) (node (node (lf 1269899) (lf 9371864819434403758126) (lf 1269899) (lf 1269899)) (node (lf 126458200129735) (lf 8707800028486463782924) (lf 126458200129735) (lf 126458200129735)) (lf 7449976937) (lf 1008892084880957468)) (node (node (lf 57727112241161) (lf 9150548936441364922432) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 8781623039076013375510) (lf 1712209) (lf 1712209)) (lf 9372063017957968363734) (lf 918839882200670272))) (node (node (node (lf 13355786375) (lf 9371909845535072895004) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412517) (lf 891802896575283236) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241755165) (lf 130857722298476) (lf 6241755165) (lf 6241755165)) (lf 3473693)) (node (node (lf 1712265) (lf 7527136367765052981292) (lf 1712265) (lf 1712265)) (node (lf 12685058221) (lf 7305577260705321746440) (lf 12685058221) (lf 12685058221)) (lf 1908841) (lf 3539291)) (node (node (lf 303139) (lf 8265006135112823734324) (lf 303139) (lf 303139)) (node (lf 12101532535098593321030) (lf 936826793187737614) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 7986913395) (lf 1144006675268616232)) (node (node (lf 11745468587) (lf 9150593979034708475980) (lf 11745468587) (lf 11745468587)) (node (lf 1728659) (lf 8707755005684329529380) (lf 1728659) (lf 1728659)) (lf 141303956283625) (lf 1144026463994478659))) (node (node (node (lf 13490266249) (lf 9150368779262130241576) (lf 13490266249) (lf 13490266249)) (node (lf 1499191) (lf 1269808) (lf 1499191) (lf 1499191)) (node (lf 1153045214564909264) (lf 8560262142076933308496) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3391789)) (node (node (lf 12147925139) (lf 9150593961442522431532) (lf 12147925139) (lf 12147925139)) (node (lf 1040447) (lf 118756383326216) (lf 1040447) (lf 1040447)) (lf 1117020815994978472) (lf 3457393)) (node (node (lf 125906229469349) (lf 9371954894725486215220) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107668906121) (lf 108861583835156) (lf 128107668906121) (lf 128107668906121)) (lf 16443662517) (lf 819750800632234030)) (node (node (lf 90673421184014633310388236) (lf 1071941932593037320) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 65426781003847) (lf 1153052357631524902) (lf 65426781003847) (lf 65426781003847)) (lf 1720444884832141374) (lf 6715389547731715719196)))) (node (node (node (node (lf 872488965) (lf 7527082315773431414812) (lf 872488965) (lf 872488965)) (node (lf 91277957943850287122169870) (lf 85221681004558) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510288983) (lf 1062968266563715120) (lf 6510288983) (lf 6510288983)) (lf 1157564758855778496)) (node (node (lf 11610988683) (lf 8265105207707556298792) (lf 11610988683) (lf 11610988683)) (node (lf 499755) (lf 936857584546742342) (lf 499755) (lf 499755)) (lf 16443580645) (lf 3350935)) (node (node (lf 117659959222406) (lf 7896071250339426730030) (lf 117659959222406) (lf 117659959222406)) (node (lf 13758963845) (lf 7305649320498383061004) (lf 13758963845) (lf 13758963845)) (lf 909415) (lf 756690503801831452)) (node (node (lf 100617059360903) (lf 9371954895824997842998) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027432077) (lf 114359276273686) (lf 14027432077) (lf 14027432077)) (lf 140204444672215) (lf 864791188510081078))) (node (node (node (lf 1006706695) (lf 9150449837458353291292) (lf 1006706695) (lf 1006706695)) (node (lf 4362477609) (lf 747682760361295894) (lf 4362477609) (lf 4362477609)) (node (lf 1007709) (lf 135253889826896) (lf 1007709) (lf 1007709)) (lf 3326217)) (node (node (lf 122887) (lf 7896017206044386557996) (lf 122887) (lf 122887)) (node (lf 1400987) (lf 1071975468972752984) (lf 1400987) (lf 1400987)) (lf 7986798631) (lf 3457357)) (node (node (lf 1279072875734867980) (lf 9150593962542034059310) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 126458200121478) (lf 6124994650483552600078) (lf 126458200121478) (lf 126458200121478)) (lf 7449944113) (lf 774711505823563816)) (node (node (lf 57727649128457) (lf 9372062987713613070400) (lf 57727649128457) (lf 57727649128457)) (node (lf 663625) (lf 11006246948) (lf 663625) (lf 663625)) (lf 9372058511608756486326) (lf 1144019869408149568))) (node (node (node (lf 11208417415) (lf 6420241649148895789096) (lf 11208417415) (lf 11208417415)) (node (lf 11363716799950764785684) (lf 1071946881670430756) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1843297) (lf 8560226107782356140102) (lf 1843297) (lf 1843297)) (lf 3408159)) (node (node (lf 10134659219) (lf 9371810775139363586092) (lf 10134659219) (lf 10134659219)) (node (lf 1548461) (lf 7674521149379438624776) (lf 1548461) (lf 1548461)) (lf 7047028777) (lf 3440993)) (node (node (lf 1368227) (lf 7896107282434980642868) (lf 1368227) (lf 1368227)) (node (lf 13490512009) (lf 118756785979406) (lf 13490512009) (lf 13490512009)) (lf 16309182643) (lf 864785697394393132)) (node (node (lf 15772016811) (lf 9371954913417183887446) (lf 15772016811) (lf 15772016811)) (node (lf 1777875) (lf 936839987327270950) (lf 1777875) (lf 1777875)) (lf 1121531563521933528) (lf 1117015860944044099))) (node (node (node (lf 11476770955) (lf 8264952085320225423400) (lf 11476770955) (lf 11476770955)) (node (lf 11437512784544503578646) (lf 118757658394672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1925349) (lf 1153040265822011472) (lf 1925349) (lf 1925349)) (lf 3457327)) (node (node (lf 12147925125) (lf 7084360467899201519662) (lf 12147925125) (lf 12147925125)) (node (lf 12819292335) (lf 7674737322161552801800) (lf 12819292335) (lf 12819292335)) (lf 15906726059) (lf 3252619)) (node (node (lf 125906229436549) (lf 7896071254737473241142) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758980235) (lf 17181081620) (lf 13758980235) (lf 13758980235)) (lf 16712114405) (lf 918829986596020270)) (node (node (lf 130303739125901) (lf 698139315498287116) (lf 130303739125901) (lf 130303739125901)) (node (lf 12618104419557713690646) (lf 15838576688) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 141304358887647) (lf 7895981168451274506268))))) (node (node (node (node (node (lf 1138821) (lf 6715398554930970476572) (lf 1138821) (lf 1138821)) (node (lf 1062952877763674276) (lf 10403020812) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 118211661586583) (lf 936857579513495600) (lf 118211661586583) (lf 118211661586583)) (lf 1153061708313116862)) (node (node (lf 7453250302387237781643) (lf 7527136365566029725736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015642742935) (lf 17181138992) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892515) (lf 1153052360450097232) (lf 1892515) (lf 1892515)) (lf 3424565)) (node (node (lf 450583) (lf 9150395804158429397038) (lf 450583) (lf 450583)) (node (lf 1441187619047702576) (lf 8560226073697495678984) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7315693645) (lf 3187075)) (node (node (lf 1368103) (lf 7896107283534492270646) (lf 1368103) (lf 1368103)) (node (lf 12249124504285802504266) (lf 90170020102166) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 2007221) (lf 1144009971319988270))) (node (node (node (lf 9463472261) (lf 7084369465202851627036) (lf 9463472261) (lf 9463472261)) (node (lf 1071952929991475342) (lf 1044920335231418382) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8120967257) (lf 140753326932016) (lf 8120967257) (lf 8120967257)) (lf 3293443)) (node (node (lf 11610988677) (lf 6715398563727063498796) (lf 11610988677) (lf 11610988677)) (node (lf 417835) (lf 1071965573368102982) (lf 417835) (lf 417835)) (lf 15906676901) (lf 3506497)) (node (node (lf 5972860937) (lf 7896107279136445759534) (lf 5972860937) (lf 5972860937)) (node (lf 125358017413252) (lf 972854491231944716) (lf 125358017413252) (lf 125358017413252)) (lf 140203773485231) (lf 810733699330375708)) (node (node (lf 8486322024707295297670) (lf 9150485886046581620800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436399631) (lf 7674737329858134196246) (lf 5436399631) (lf 5436399631)) (lf 140204310421719) (lf 1008906383028650038))) (node (node (node (lf 4764852231) (lf 9371846795140289593372) (lf 4764852231) (lf 4764852231)) (node (lf 16308936883) (lf 1044920335768289302) (lf 16308936883) (lf 16308936883)) (node (lf 1826971) (lf 135254426697816) (lf 1826971) (lf 1826971)) (lf 3408153)) (node (node (lf 9597722761) (lf 7379517379178834346028) (lf 9597722761) (lf 9597722761)) (node (lf 4362575901) (lf 1071984265065775208) (lf 4362575901) (lf 4362575901)) (lf 15638257831) (lf 3359063)) (node (node (lf 19193643030) (lf 7896026217641687826484) (lf 19193643030) (lf 19193643030)) (node (lf 57730333745223) (lf 738668407435853838) (lf 57730333745223) (lf 57730333745223)) (lf 7047094321) (lf 900812295390167080)) (node (node (lf 92919873962120) (lf 9371909869724328706120) (lf 92919873962120) (lf 92919873962120)) (node (lf 14027432137) (lf 108862657576996) (lf 14027432137) (lf 14027432137)) (lf 66528306077785) (lf 1008916278633300040))) (node (node (node (lf 4899020807) (lf 8264916056523206393896) (lf 4899020807) (lf 4899020807)) (node (lf 134702322458773) (lf 936839992360697894) (lf 134702322458773) (lf 134702322458773)) (node (lf 193520556769360) (lf 8707836089169320017990) (lf 193520556769360) (lf 193520556769360)) (lf 3178789)) (node (node (lf 1946329107) (lf 7896125292435443646508) (lf 1946329107) (lf 1946329107)) (node (lf 532543) (lf 891787497708060680) (lf 532543) (lf 532543)) (lf 128108474212521) (lf 3342691)) (node (node (lf 29140078338053) (lf 8265060178308352278580) (lf 29140078338053) (lf 29140078338053)) (node (lf 14564335817) (lf 1153035863346249742) (lf 14564335817) (lf 14564335817)) (lf 13724918087124272316468) (lf 963864889196724268)) (node (node (lf 26941055131661) (lf 747682759421771784) (lf 26941055131661) (lf 26941055131661)) (node (lf 16443449493) (lf 114360350015526) (lf 16443449493) (lf 16443449493)) (lf 17181868268) (lf 6420223628153316507676)))) (node (node (node (node (lf 1204359) (lf 7895990175650529263644) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 1044920335097200652) (lf 1433647) (lf 1433647)) (node (lf 8191327264458147414166) (lf 140750776483888) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249067201)) (node (node (lf 24740957888517) (lf 7896107275837910876200) (lf 24740957888517) (lf 24740957888517)) (node (lf 1107989974220161190) (lf 15570526312) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1089999768121016482) (lf 1153049062452035672) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3408183)) (node (node (lf 5838659591) (lf 7527091332868290822190) (lf 5838659591) (lf 5838659591)) (node (lf 175926223011888) (lf 8781623031379431981064) (lf 175926223011888) (lf 175926223011888)) (lf 15906726061) (lf 3383707)) (node (node (lf 88859811120682653817520134) (lf 8265060179407863906358) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124504285601153036) (lf 10066722838) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 69827109511223) (lf 1008905279020490804))) (node (node (node (lf 10000375941) (lf 8264961085922410414108) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622125) (lf 140747891392526) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711885015) (lf 114362497499206) (lf 16711885015) (lf 16711885015)) (lf 3514795)) (node (node (lf 13758734477) (lf 7895990184446622285868) (lf 13758734477) (lf 13758734477)) (node (lf 1548459) (lf 1044949473161969744) (lf 1548459) (lf 1548459)) (lf 1892455) (lf 3211591)) (node (node (lf 153937533632520) (lf 7896125293534955274286) (lf 153937533632520) (lf 153937533632520)) (node (lf 127008023060679) (lf 7969885229540465754124) (lf 127008023060679) (lf 127008023060679)) (lf 131407344877742) (lf 900805692213452828)) (node (node (lf 57727112241189) (lf 9150503900445091135552) (lf 57727112241189) (lf 57727112241189)) (node (lf 1504246260973486094) (lf 9076734915458884042774) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 140204310323383) (lf 1144014371850010678))) (node (node (node (lf 9597689991) (lf 9371864809538799108124) (lf 9597689991) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 747687708499165220) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122059885199514) (lf 134155988795496) (lf 122059885199514) (lf 122059885199514)) (lf 3375389)) (node (node (lf 1712271) (lf 9150404810258172526636) (lf 1712271) (lf 1712271)) (node (lf 12953559221) (lf 1108016360619688046) (lf 12953559221) (lf 12953559221)) (lf 16577781959) (lf 3539287)) (node (node (lf 1843357) (lf 7379562419573154644020) (lf 1843357) (lf 1843357)) (node (lf 48933703852041) (lf 7674593210272011567118) (lf 48933703852041) (lf 48933703852041)) (lf 1657385143260282928) (lf 963862685005930536)) (node (node (lf 127554691563656) (lf 8265105227498765598796) (lf 127554691563656) (lf 127554691563656)) (node (lf 1728595) (lf 130852890460196) (lf 1728595) (lf 1728595)) (lf 141303956300021) (lf 963882476215304259))) (node (node (node (lf 13490004103) (lf 7527055300772736909352) (lf 13490004103) (lf 13490004103)) (node (lf 1098977826827436180) (lf 1071947981182058534) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272273) (lf 1153049061244076102) (lf 15101272273) (lf 15101272273)) (lf 3162407)) (node (node (lf 3556941829) (lf 8265105209906579554348) (lf 3556941829) (lf 3556941829)) (node (lf 8523341879) (lf 140746615554056) (lf 8523341879) (lf 8523341879)) (lf 1049465172316979368) (lf 3285391)) (node (node (lf 95119098552453) (lf 9150548929844295155764) (lf 95119098552453) (lf 95119098552453)) (node (lf 14564270217) (lf 82473304375316) (lf 14564270217) (lf 14564270217)) (lf 136905641320629) (lf 1144008874291871788)) (node (node (lf 59926672416781) (lf 936833943771676680) (lf 59926672416781) (lf 59926672416781)) (node (lf 65426915254343) (lf 8560226090190170095654) (lf 65426915254343) (lf 65426915254343)) (lf 16376496316) (lf 9371702679952213475356)))) (node (node (node (node (lf 1335443) (lf 6715425576528734748700) (lf 1335443) (lf 1335443)) (node (lf 25841409253391) (lf 698140415144149006) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 1071971067906097200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249018081)) (node (node (lf 9887797112474035109892) (lf 8265060171711282511912) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9076653868811560468630) (lf 16510050422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693605) (lf 1153051262549065832) (lf 7315693605) (lf 7315693605)) (lf 3391803)) (node (node (lf 100065692762246) (lf 9371765740242601426990) (lf 100065692762246) (lf 100065692762246)) (node (lf 614467) (lf 1153052355618258952) (lf 614467) (lf 614467)) (lf 1067481769849749676) (lf 3506559)) (node (node (lf 127005338443943) (lf 9150548930943806783542) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980237) (lf 1071939182068629526) (lf 13758980237) (lf 13758980237)) (lf 136905775538391) (lf 1144013272338382900))) (node (node (node (lf 1220741) (lf 7527136358968959959068) (lf 1220741) (lf 1220741)) (node (lf 35737416605737) (lf 936833944576983060) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950553) (lf 127557308317776) (lf 16711950553) (lf 16711950553)) (lf 3211529)) (node (node (lf 7527046286980775231620) (lf 7084360466799689891884) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564827) (lf 1098992668690514000) (lf 1564827) (lf 1564827)) (lf 7449927751) (lf 3457353)) (node (node (lf 1286173) (lf 8265105211006091182126) (lf 1286173) (lf 1286173)) (node (lf 117661167575174) (lf 8560262104693537964044) (lf 117661167575174) (lf 117661167575174)) (lf 7449976913) (lf 1116978477548462108)) (node (node (lf 26940786647049) (lf 9371909865326282195008) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510223437) (lf 9076843001849941131286) (lf 6510223437) (lf 6510223437)) (lf 9372063017957968363702) (lf 963875879145463872))) (node (node (node (lf 10134610055) (lf 9150593952646429409308) (lf 10134610055) (lf 10134610055)) (node (lf 64324987297813) (lf 972867689868099620) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101321431) (lf 17181818990) (lf 15101321431) (lf 15101321431)) (lf 3490077)) (node (node (lf 114358739894408) (lf 7896071249239915102252) (lf 114358739894408) (lf 114358739894408)) (node (lf 12685058205) (lf 7674512142180183867400) (lf 12685058205) (lf 12685058205)) (lf 8121032807) (lf 3318163)) (node (node (lf 319523) (lf 9150449850652492824628) (lf 319523) (lf 319523)) (node (lf 14027399367) (lf 972855590743572494) (lf 14027399367) (lf 14027399367)) (lf 16577896691) (lf 783720904101576748)) (node (node (lf 11611234443) (lf 9371954907919625748556) (lf 11611234443) (lf 11611234443)) (node (lf 16309215443) (lf 8707836070477622345764) (lf 16309215443) (lf 16309215443)) (lf 136905641238745) (lf 1008923970718318659))) (node (node (node (lf 900812293645844612) (lf 9371729708147047514152) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 65424633258007) (lf 1007664) (lf 65424633258007) (lf 65424633258007)) (node (lf 843877) (lf 8707836094666878156880) (lf 843877) (lf 843877)) (lf 3457325)) (node (node (lf 99516339626117) (lf 9371954890327439704108) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953575607) (lf 127552476479496) (lf 12953575607) (lf 12953575607)) (lf 109412288176133265261412394) (lf 3482023)) (node (node (lf 99517413499013) (lf 9372062981116543303732) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560262142083443769480) (lf 114359142055956) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16712114405) (lf 864786796906020910)) (node (node (lf 90673421238059478307651596) (lf 1098963530357309448) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 65426780905495) (lf 13959299120) (lf 65426780905495) (lf 65426780905495)) (lf 1720444884832075838) (lf 7084324429206577840156)))) (node (node (node (node (lf 1409359877) (lf 7896017197248293535772) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971431) (lf 10403037198) (lf 131403384971431) (lf 131403384971431)) (node (lf 5973401673) (lf 1071975465952673840) (lf 5973401673) (lf 5973401673)) (lf 3162371)) (node (node (lf 13758472331) (lf 9371909852132142661672) (lf 13758472331) (lf 13758472331)) (node (lf 1007677) (lf 936857582399258694) (lf 1007677) (lf 1007677)) (lf 1908965) (lf 3375425)) (node (node (lf 963870385950048390) (lf 8265006131814288850990) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1876169) (lf 7969732107153134878732) (lf 1876169) (lf 1876169)) (lf 1040495) (lf 774708756574732316)) (node (node (lf 127005875364007) (lf 9372062982216054931510) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323533) (lf 118757322850326) (lf 130306155323533) (lf 130306155323533)) (lf 140204444672183) (lf 900819991971561526))) (node (node (node (lf 1543577607) (lf 9371810766343270563868) (lf 1543577607) (lf 1543577607)) (node (lf 1466419) (lf 85222217875478) (lf 1466419) (lf 1466419)) (node (lf 680011) (lf 17181573200) (lf 680011) (lf 680011)) (lf 3178765)) (node (node (lf 385039) (lf 8264952087519248678956) (lf 385039) (lf 385039)) (node (lf 855787295240175770) (lf 1108004265991782488) (lf 855787295240175770) (lf 855787295240175770)) (lf 6912794663) (lf 3490125)) (node (node (lf 846763051944411276) (lf 9371954891426951331886) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1646665) (lf 675618012652552206) (lf 1646665) (lf 1646665)) (lf 7449747505) (lf 783718705078321192)) (node (node (lf 92919941079177) (lf 7896125307828606435400) (lf 92919941079177) (lf 92919941079177)) (node (lf 794705) (lf 891802890870849572) (lf 794705) (lf 794705)) (lf 2039929) (lf 1144019866924638272))) (node (node (node (lf 13355901063) (lf 6641602578033813061672) (lf 13355901063) (lf 13355901063)) (node (lf 11363716796102272647188) (lf 1098968479434702884) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1585320401323098192) (lf 8707800060372300988486) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3440927)) (node (node (lf 12013707411) (lf 7527172396562072010796) (lf 12013707411) (lf 12013707411)) (node (lf 1548445) (lf 738665108900970504) (lf 1548445) (lf 1548445)) (lf 108807751456828358694338600) (lf 3473761)) (node (node (lf 1400995) (lf 8265042163909842763828) (lf 1400995) (lf 1400995)) (node (lf 119311039013063) (lf 134149948997646) (lf 119311039013063) (lf 119311039013063)) (lf 1108019665060905138) (lf 900814494413422636)) (node (node (lf 15771984011) (lf 9372062999808240975958) (lf 15771984011) (lf 15771984011)) (node (lf 2007251) (lf 972868784883105830) (lf 2007251) (lf 2007251)) (lf 1040507) (lf 1144037459110920259))) (node (node (node (lf 13624254603) (lf 9371756729744811786280) (lf 13624254603) (lf 13624254603)) (node (lf 11437512780695877238806) (lf 127553751547952) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1990885) (lf 8707908152260916215888) (lf 1990885) (lf 1990885)) (lf 3506479)) (node (node (lf 810733704834072708) (lf 7379508373079091216430) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 17114325175) (lf 7969885227341442498568) (lf 17114325175) (lf 17114325175)) (lf 16040943819) (lf 3424633)) (node (node (lf 8412526040113757855906) (lf 8265006136212335362102) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15772246155) (lf 1153030366190682132) (lf 15772246155) (lf 15772246155)) (lf 136905641205941) (lf 963865983540813870)) (node (node (lf 130304812884133) (lf 698140415009931276) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311441748119) (lf 15972810800) (lf 119311441748119) (lf 119311441748119)) (lf 141304358887615) (lf 8264916049926136627228))))))
set_option maxRecDepth 524288 in
private def p24326 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c370469d8dc61afa314c69d0c5118f634e863c8c4f1b5c31346b18dae1ac227bc6f709ed1af637b86bc8d6f1bdc35b46878e021a1a34bc70b0d2d189638586248d771c2c35d46998e1e1a62346c70f0d19190638486408c3f1c1c30f44f78dda13da23cc6e708f1110636a84408d331b4422046978da61102154c6990551189634b82a880071894001461f8c3e000a313c627000518a631480029ba7132c19a4d8b809a362a6cdc3491b3535ae0ad8d6a82d3125c0b44d6f88b235ba071c13301c507860af81e0834705740d141a182ba068209fc131027d06160ad81848307056c0c1417f82b605fa0c0c15b0301093e0b0824e99df01746774d3b85fe34ea671c06119c50e761ce83269ba30ae415a828e841b0f44206420984120abc1064dcf86ba0ce26e6c4cb0671372e14481169b4312946d04cbb85fa32ea6e4c37d0745370e2648dc29b8f116c68c4cef82ba0a2c6774dc599860c126e0c3151b81370e2fd85b4834f01740ae828b034d124624885c71ad937061f8832c882b055c20a4dbf896a361a6dec4f90bf614aa685c4d31a1518ee36b863b00d533960308ce49b77015419c4db9867e0ce26dbc1c300ed1a5638786950551364e2628d929b2f130c6cb4d8782ae06c46c34db589363652244c4890a5d337e0ae8cde9b6716941494db185a208126d7c5a5082536b62248445081936ae15c82229b530abc1114d9786e2365a6d0c0331b41369e24380189b4b0c5413c8d7d1b16100620086b09b47126c019835b1b430e841934397872e113a6c9c49f1b25367e26384ec9b3b16542474d9b808612ea6ccc559057d06960ae81a49b2f127c2784d9589f2145a6c9c35b09d5364627c852e9b1f17ec2984d8d8ca2197225ec1dd057d063e0ab84bd04f2063a6c5c157097e063a6c4c4c10a5d361e108818c9b0b083c06244bb862a12ec1f7832c88031b5c33943ff88020ffc227441584260632209c413088610526c1c06119e136061e884109aff155c254848e809309e40244d7d89760fdc19642958dae18ea149c29305660a52024c157009135ee0048005022d35e60028118809312d4024818e84e7016c19c426f84e60ab41374d779952051a66fc06119bd35d61b4811d893e13aa08dc11d001e046a6b9c59f1a2934c61738d309ae3037407f4d6f8556183430346778dee19da6b6c4b309bd35ae25681849ad30f842274d6785fa0a326b2c0dd0231358e61b8c3b0a6a30e20b4c155004a07c40b44d5f8aae357a2ddc0fb04d916e62dc84850b75069e26881a69ac30be4673469b8e320aa4355869a8e2709f438986918e021a426afc4c90bf616da2ffc5ff05f214b26aec3d30abd1be607f83ea8d5f1abc38486f89ab7057c0eb801898b3004424746fb98b2171c62346ef8dde1bea6acc243057d355e2e18c409aab0ac415e82049aa70574266848e9aa319bc31a4d4f80d619a633487090c6d1ba633786e88d5b01ac35687070c6935361b684ea9a9713042764d4985ca0c2237fc2c7061118ae31586fe9a8f1c1c3564d4582aa05a26a1c3bd0a913506111852e9a7f13042754d3d8b0e17aa698cd3108c534ee22d85b10c0934e61768107028d34de17880bf029134d62c18571091d34ce2328d31861634be37086e30d4d185617d84590c2a181426482d31a5717b427c862287231164695438b871610ec1c84d2d8af217ba695c6151a530bec3034d2787f63496365865e8c4717ac2f685570946123a310c0030c46188268dc05f1a35348e2ca86050886157a690c4650bee347e65386d89a3b1b74324c7010c91346e20584cf0679346618086089a2f124c0b44d1585fe180a689c3df089d344612582be9a1f090c1474d0d986a30dc2e28c3c9a17100c19e4d0980260462683c15b00720062682c3d1089d340e1ad8cf69a0307541024cff9456113a67eccf90dd533ee2568039064d33e6384866886c30d8467bc4c50671037e06f82be810f04d40434ceb89a6089232dcceb0cb533d628c8228875f0ebc65bc62d0cc11b0e65b86c299e713e42954cf189a60ce2677c4d103490386070811699db037408b46c18d8233ae38786d899d303e4079801899cf07541144ce589a60cf2671c15d09a6069a670c5190a9d1bf628c85050a9d190e37e86428d171c3c36046318c621a2a66fc4d303491b1e38786c699bb194436d462d8c5a1b0a33ac70b0ce91b2e31586ca99b71a1c380865299b31c342a74cd7899214aa66ac1d5044913d626184ea89e713cc23d84f499a71214244852a99a311ec23e852a8e1b1c3438786f08deb18b437a4ccf8bbe147c2f94ccd852e0ae41164ccb82be058415f46578bbe0ba428f8657061133260ea820a9947177c65146578cae17da651c51f1945331e1be844e998b0b7428a85ee99871a84328c70b0ca133060b682d5040932fe12e8cbd8d421a1638586849977090c65cc1d505aa0afa319c6330d8e0fea337c7070cdd14ce32b830c8a6314c42418532860f0c1c354c6310d511a063188680996f1bdc38a467d8dee19f265ac0dd003132ce1e883ea995b177c6564cb18d3e32be387865a995b147c17a85f719570524654c7170cc71b8c3314ca78e1e1c32652c2d5040d328e17485f70616195e386870f0d3d18be3178656861f0efc232430d861e0a641864ca188a60b1c09d4c9f85ce051a64ec2e30619) (q (ReplayFast.packedGroup 6 0x2984193836b06d227a40e581ad0e7928a609981351a0d1d9e50189fb140208440f68ed481231d9c0998135012207b40f78a2914012a9609a80c5041e3812514c15b00311d8e17383088a0f04cc09a8763003102463b382b1057a082c76c844d026604d46838019090e28a455283a30ec62acc39e8edb00ea0cfc098871f0a0e0ee450589ef17922a740488ed6956729b41b889e7956606ac0db89e69567293c0d889e4954b0da41b581cb0e7a29b653681b90366293a536ca59035629aa514c135026600642408ed9089a0c9c1d18135026600642458487057a0adc29780cf04451d9e15882bd04163b640998447056e04d45088a6d0032056c24084870916296c0f581ab0e7a3b6c5528ab30ebe0cac51487670ce233e47098e01158a12642758acd0a5616742ea86049567056c15882bd04161134559876307460da41b581ca9567056c03a81cb06d20ee45594edb86720d741ad81ca9b0b01d40e54a29826a12fc0268ddd031a36145144ed9826604d40ae80189daf010c6a74ed5826604d43ab80189da704240a24d3d85b234f2768c09302793b061db8451012604f471a8ec09d9f0b8c13d83090d221a8a766c4ff089d3b2e0af815d04453b262298e409d8f177c22986969d8b0f4420b4ec383b608a2760c4511cfd3afe2b98585091d3af671c8d1f08c53aee32d8466816702cc09f4eb9889211142084eb7829207e632d846283eb07e414e81f49d6b185c759c5791d593ac60c982269d5f13ec1c04ead85be17aa755cca71cdd3aa626a81ca9d4f12ac0c24ea5860208ae2ce845b0c09089e11582b5044d3a8e0c982929d433744112470587721c1274fc3010c0d3a761ec80e29d370b4c2f64e998a423a5e17a85f69d2b136c2e646318c621732600cbfd0bc63002749c2c902ca0982748c0bf0d03087434083b09d1f186c2f6469b8bbe163c120869b0be93a360f2825899eb02e467a467f8cfe0872745c59f0c0919fe331867e9d1305fc743c4ab094e17ba742c1d3046207da741c2df0bd93a066538e569cfb19d43428e7c84b70a9c0f2825a9cff0de41c64e7d83ee0a9c12e4e7b8c2e39e62bd85ea9cef128c6ca470585d23362318c6310e0939d60ce8d669ce70ba42fa47038d7e1c0a72cc2dd08b2183417f85ed0c0a181c2878e589cdb029c7364e7183aa0c041144e6f85ea395a736c09d003139ae0b681c69cd3090c1364e678c5a0ec2732c5791cbd398e22283a299b3147c66c4e6188920e8a72fc2dd0c2e17aa72ec379070d396e348865e9cb313243114e578a3e17da72ac58d0be9393e26d8e4e9ca705b472885e3040d39460b6826a9c9f08cc5fd4e4d8dea1542725c3d1081d39261bc83b09c8f016400c4e45815e082a66cccd90bed390e65b83b08b7b13242de441b8836119a361c6c307593906076813a9c7f17dc36183b08a03082c0428501070138f62c985f49c77042c13e4e3985de163c2fa4e37898e0682340c6810d8938d635e86549c6718ac2e64e318702113a717c3eb1c5b00dc3874e2b8202162c1484e298326088a1b2c4a102fd0cee1b2833a9c3b127470e4cb580ae32d2713c4bf0319353e6a78e009c4b015c08c46e38dc6362a711c10b1b1538860108d4f1c25387e11080c49c3b13042ea84ec9c3711643024e1980b6373270bc63b0ce512b6256803903051bde02c86f6891312142444e15806a12ac13381829c27124c7004e11803a00f4035439d86ae00cc1ce4e03893e380a20ac4b90829383e24e85d509d5383602f8cf69c0f12e400e8e069c170da4277450386f6140a704c2430521381e10c8e0580d635440c64e0386b60c9a269c4d30345380601281eb1a8937fe25581829bfb090c17e82909bf711ec0c04df985aa33226fbc0d1074537d625681809be712d40da818c8e1317ec38446f784421bda6e0c04b1b8107f62b5848e80fb07f427e807c97b30bdc1894bc788c61a5c36d4bc589a2068a5e1c24b1ab92d260ee848e80fb01f40f046ed8dda2d22385c4c90e151bb65e483a717921bb45e3836500aa2f0c2a38bd8978701545e1853b067a2f126f8c45d02a537be6688d4a9bdb13046f5c49b09d937a617f82be8b7b334c2de4de780a2359219ec4cb067937962ab85cf1b85378e27c8d7e97b30ea419e84cb17b1378607a80e28ddb2d245e483a70dda0cec5e34b478212041c4c346ed97921bb45a34ddf82160cb2376cd8717920e9c376488f8212223a6eec2110319376e15582969bb300b46ebc49f064d37565e58bbb03662ef26dfc32709520faa6d2c23b1945036e06d802300f218826c3c055066d0cee02a833a9afb0df40434d5794aa113a666c2fd1999353615c82968c4f189c3394d1780a204625a5c49b09dd2d1e5a58547168d2f4e6578146969b011410884b5031910062008d8a8e1f129419344e589ca174c2eb855f091d026e04d80188e17334c2da470999a6370a383c4c119e51c061d383a516991bde26681a28ddb2efc2a38bd28dcf176435546e384ea046a19dc4c5067512461a384908dc300f46df46d78082361a36ac04d1b491b4e18a8d7c8da317046ab461582aa345a1c8c61507211aae24f8d4c82d705540b5419182ae06420c5c15703150cb618a832c831b055c0c645f98bbe17e22fac5df0be917ce2ef85f28bef177c2fb46658d56199232cc6ab0cb11936355864c8d7f) (ReplayFast.packedGroup 6 0x13b2269c06b1aa21052258c56b0abe17442f5436d9a060ca41b0800114ea04cc09a8a0f13e62abc535801d0362010429f8ac71a0e296406b84971a9e11dc5524361800229d4258836d141e2b1c4f9801d1502134c55b8a6b0362010420a8673052a01ac19f8361144e278c01b8da6956f04cc09a815d006e00624f1cdb91c21134e540800106da27cc53a8a0f09622b1c15e813305620adc09a8ab706c208a4513821509a6341c1028a5903d6278c42e44d3835206c42698a6a956f28e41af8a99824e2aea540c00106da2a8c000836d09622b1c1d580cf144d296e5378a650756286a37bcd2f061d0db609a813305620af437b836c94a7089455945d7856213cc2eb8ab68ecf06dc529436d8122126c225839b06d238b428b848306da1d9c6ba4271856209c24fcc021003a2802258c09109620262356c0430d5a366a4fbc4c10a551bde68382048dd7165429544b185620af4514820486cf17644fc400181220af409982b1026a0d9c0008d07040a0262000c36700020cfc25889ef068627dc4f644b180020d9c19f8351069627dc54e436794ea14f45494361857a0adc09a80c519d609ca000c133026a341c000403f8a7a2a9a000c03f14ea024415e82b1040a14f40008a1301331294258400194ea14f401f8099037a000426a801d06c21bdc25980431c4201ac52b86351a8e387c1f683670266046451d81cf111d0d8653a81bd089a111c22586eb06c22974710803d019e33fa375c6eb14ad278e67881ca807f29d401f8547141500fe09981351a0e29d404c81bd0002278c37b8a5b1c2614f4375866d052a151c01f8ab494b729d42a38bc893ef386406b49e3803a06f409a84b3008638845e483a5074e297450c8aa5018a088452746f7837a135422684470896355c710853d008200f45538a651442073c37b46eb837a388429e8041007a2af45348a81144900fe00e8e1100d6010401f8edf147a2a0450b45c787da0462249c4c91b7905ae0dc8e12813329d404882bd02660ac409a8d07040a14f44fa84f9094a145c1cd854713dd000653a8091026604d400089e31a0e27940dc8e130a7a33e44fa86eb0132171c4fb85e313f1026609a81331a0e27940dc84931ada151c4f68a5b13dd000654c8a75037a024415e8133056204c409a8d07040a00045008493004202643758cf902d60944092812713fe27f467ec0371ae1026609a81331a0e2804249853d1ada151c5098a0914b6282a000c4a5037a33f404c800099fb04d40998d07094a14f42a38a5d179212c61cd8d948133124c7098cfd0961000600e81bd03d6384c710853d0cd619b400080430082190c14a80990706145c68d84f9154d2a6604885c7152a178c54c4acf959e13342648a70959f2b3c2688a6e9a37346c26584cf159d387e021832c9a3704d468d8a71159e285470f8e111459346e68d8ee71b7a04945244ee7824a2932772c4f91aa53b8e53d84df894a3b62258c4b10b8a137a770c4830a2d3b7e099840302313b760bb82049db712941b38ed987360c9a6d3c133026a369a705ca1d07562a0a700c3ab14392b3653c83a514f52b0624d837309d5139627c84eb09ca13ba1b6c36d056235d4138c271156f17642f547678af20faa048c09114e913c626384f081230244548436186be373204ac079013102460488095005a27aa138c49d0bae13aa04aca070ece02441388361156e010c04a8543144e2acc107822114d606c425f818d0ce233e40b4803914b10256021831503de006c03c8543007200dc52c8a3902aa06dc0b486670cd6187c32180e701292ade52d85431545296e265835706710d861b0827100ca1d9c048801b026a035c2a28aaf153a06f470c833f018a08845338041096a2a9224bc33f06a238645514361889a0e8c13881ef01220ac415e820b092e0d841a286e78642237a24bc38506c3150c557427183de1d9c048801b05620af4105844d02620aec52d816302aa125c0db8e010cce2b041b083a30dce0c540218d4f068a2adc01b8271146e095c3f988bb011a039c30f46e795821304032801b0dce0cfc06b8e1915991b9e0db84971c0219b414a866b0c8607bc6a78e11000202641c28a23153a0d6c70c436194b606dc24b8e010cda0a543b38091003604d41b086e71a9e384402180411442387c53246e7958213045668349151a13043738a98959b2b3435585d915552b362258acc958306dc24b8e010cd6190c26081ef003612747058099000201e46a7833f09d6383c2eb8ac106922a2470c8a1e9daf3b5c54e834f15413b5e1a283491559382e0db849700360e14705833f06d20d6c6a780431539382e2608e0f153138160768a32959b00dc1f54a81826a387a52dc133026a28466838a528ecf14e45494091826604d46838a8101220ac415e820b02660adc09a801902ba08945598ac51daa296c3b38a1094b707ac0f78a5a958b2b1410a821114dd2b1622684470896286c1098cfe956704d40624a8181220ac415e820b02660adc09a8a81140a2a0c52881f1003205741128a611daa08640628a1c81230ac415e820b089a04cc09a8091150228145148a5103e22acc1d1801902ba121c5308ac503523b6c0b48a790cce12fc026866f031a083c06280bf14392b160ae8a61090e120439e81af1c1629fa559ca5103e204cc09a8507070a29ec00c815d0902))) (q (ReplayFast.packedGroup 6 0x13e42978acf0d5a3b6c534410d800200ec00281a1152229fc5078a27003a21bc03586350cde0434523805d14d612fc36b410d944e283c0008cf100ca040408680628fcf13e42fd852c821b2a44002886f07562b1c266803b002204323a0c1950a5d043654884f9003a0684158806b0c6a351c36984b11595024667880010076068454882bd056e27e442e806b0c6e18d467c8d4701220c543f38223033a08a402e81950e8229fc52c8a0f144e291c0aa8d4f00f2188423b810d06591d0618a8001007606844fc806b0c6a351c6aa84b3065a279c50c8a01147601e408681110e82187a4f3c0010076068403586351a8e12cc19683150c6e05544f38a1d140a28fc03c810d0c41279e0d08a911c42151c04c8a0a81232a8c53c80910c2a29523f3c0010fce01940e5819b007606845488cf110ba279c6858d071a06388468dc53d1425342e6c88a9093cf000403281cb0336017401d81a113f22a44678885d00d618d46a3801114fe29645078a27148e353c1d586d309322b1c56588739bc62b2242ecd55000200144f3885d069621be4378345155d21765518351153a026401f47e79aaa33c4000800500ca068454880d710e6340c3f3886f0122288405f885c90df0d2c1a48edb15751f9e0d08cf110e61134223806501ae3554098844b0fce342c6838d568fcf1f9c42e886d07960f1c166886e9a17000401d89f900d618dc67c8d030a4608c430a8ac69a0f28641d58a5c9a07382c53c487380ca035c6aa8099152121be4398ec110dd33c6000806500b6035c000800515220d5e1ab84de897312e420a818d04322872675ca6b0a7a29ba531c05b01ad287e19f839b19f51d9e265852e8ddb299c1088a2283432a440d085d30dda27aa2e9ca8f037a29d20d0c1a90dda27ac0d084c30ece126c27685d319d506860d087678dda06a43b38a1f13d6000402e8a6283431bb44f581a1098e298a0d0c1a909361d9c50f8001000a060c37689eb02b60af415b82bb08960a446788a6300b2068411484f9091e15bc2af4a6394c606c453a4cf1835237aa50fc031143d1d9e37689eb19e21d9c5284cf1836e29d2675ca41024a2a3255bca5702ba04cc09a8037003201740928a3a943f129c10081808ddb1bb402880248ddb1bb401481a9146601dc027805501aa2a2c50f83a7151128ce03780248ddb33ac24d81a90562111c15d844b156e28cc1ba8077009e014c02a83e304da060c376842f1b2e105a376c0d50dda29d40d58a62946729045198123151933ae5478ceb14ea06cc5314ceb80a60092063c0c700012ade00280270001009606a80d10049190e264852e8c73025c3218638956704cc09a815d00c2006254cc4bf1bbe362a540c08914db019406b4a5381860002527c05b1565125e1a28496949729ec55a841514cd28e60888593149528d61638d37145332c418449e794fe0d2c53c49e5817e21b2373c66b07520e9c553466b889a111c2258a2319fe0e9451044e59c7232a469c44b19b7a188a1b6c49b00220aec22584c109c90dae2658d9086c302e406b416b88e617aa04ac4a5005a0dac76c4001804a03540004025800200940ae89e4804b12c40124091889a111c2258a0903d6355a012c36d05620af45148205000229d404882b704461b9c4f38ac5142229b451a802503d628e40b5866b0c861294016836100ea0c9c1c18095144200b46d38dce9473289c1088a6a946b293c1088a18942313e46c449e794ea1b9c15b82bd04460db41588a29040a00044f384870eae07ac6e78a5493eb293c5368b4d14b1279e00089e5826604d401680188dcf0adc15e822306da28a40008a751412280c4fd8a010356084437347018c1617aa373c133026a00b46d38019067201d439f436d86da12c437382bd09620ac4514820506da000453a82b7057a088c0998135005a369c00c848b0a5e2b143ab81eb0e011d7e15e82b714a51b9e1d389fa89630334000436d800204cc09a836d02b600ac00c436d94ce282c0008a75057a0ac415b8205179207ac0d580cd0446288c108885d00e23b521b0c133026a1cf400c400186c20004545431d946e04845224001877204cc09a84b10002341c4f2400189620db44f6800104430e944fa400185620af40b1820514ea0244000836106da088424d84f9098236d418e831b038e13ba283c49b0a0d12c60488a7500020d841b68221093612c419f83451dae14fc5538507898209c613884ea896329d41b0800106da088409981350962282428381b70dcd141e09981350a0e1b9e6838a008a0f010c048849b14ea0af415881630042081429f8a1309f236d418e8a03074e12fc55289fa8963279c25882b1057a058c102875f0dce141a3afc2b1057a058c1028133026a0c9400c831b0ebd12c653a836100020db41108091089a0af41588447089628a41028d57003a126c1d28a5d09f236d418e84b093cf29d4099813503d62842258c04313ce293c1d384bf154a286218ec4c102660ac415d844b026a05746a98019063a12c427546419486048451a4221826604d4507822103d61902110ca0f13e62abc5518133026a0884320cd0714b108861dc8043068a007409a81b7074a01ac6a78ac70c6e11dc3208095144e2a94062822114d50db6000836d1a0627cc09a813302ba006401b8a390242291c6858a9893c715ac2af41c18382) (q (ReplayFast.packedGroup 6 0x68403586351a8e19bc297852b041e389c51e86d314e217ec539439f898213e415e82b71a820004008849b098213e424782bb08960e7c6f689e30022126c26084f90dd6123a1cfc4c109f21d04000436d873e010c0d0806b0c6a19bc0008091003e0e841b6805d082a12dc5494415808601ac31a8d47089a111c225832d082a33fc52483a707e22ad41b98abc882b0e941d58a23142e0dcc1f88a248743010c03586351a8e19bc000805900ae0e841968477074a10545338a3d06e60fc45344477808601ac31a8d47000201641d0832d00ae19bc5378e2314910e8625b84bf14dd0e7e02181a100d618d43378001003e01945488363073a035c02c805714960e946a3866f008629bc54c8a4886db0ca452d8ac51c4d0d8e008849b09f2130424784eb0a56111c15b82bb089616543028e0f0abd02461b5801f03422a441b18a7906da0e7453d809109222a0c23b8001073e0e82248c39d06c62b32048c01d0122281223bc39d14f60d8c53c80c9074e28721d0c04300d618d41d38d47143a015c371439f898236f4543439d95220dac00f836986d2137a1b6c33f068a3b8a1b1c36b15220d8c1b68a7d069e0d5c53d436d86c60cfc1cf805b143a007c2628a9106da2a0c1d48a7b158210bc19a4363873e016c50e836b15662984020801f03422a441ce8a7d06c60db45418e070972281433980910c750e761cf805f07390e7e00f8a911b4600021cec125147d0dae002803300010a563af8e0083c703240004049856214ac25889e6807f0014000803106e6071c2eb401f9522012400f833f1b41007e024801f007e29fa0c6c15b00620062065c3a7144d00fe0d08a91026604c409a80330742368405b81e304022964010803f14d605745598019154600ec02c805d00d6289c52386370c6a33e46a38d4507561b4c24c8ac715962b3c439403f80420194020806b0c6e18d467c866f1a8a11dc24c86d7031a2b24513820f07c6032c5278376803f01245488131026a007c01f8295003600841d080b7073a21ba14ac03f003e0124548836b073e0a540198ab2873f012400f803f15220e7455a853d14f50e76252839c86d72a440d080050076018402d835714f60e7c533429586d6299c020829486d70af415b836b0196088a14ac4b505290e7e5118e170dc10a560d08a91057a0adc1b58aa5044500fe0248033009200fc1d08a90807f007c559803f009206840988135016e078c1cf86150cda0a540358041007a032450d439f952204d409880b70402151c528403f80922a442a38090803f0124548803f092e0e7c00d8021003e1ab42a381a1152204c409a83a113f202dc1008bc914623b6c1f48a57156e297c4fa86e909210e7e2a3803303422a440988135073e010c035863719f20e8405b864303c618544fc46438342010c03586350cde18dc67c8a9109f204c42258135016e078c1008615179227d40ae84cd1db62adc69a83ea873f06845488131026a2a741cf80cb016e28840f18201007a295403586690c29125e0d08a91026204d453c8043012201ac31b8cf9092e0e8401980b6892f068454881e3040218545284091826204d424b403f8092024442e803f03422a440988135008601ac31b8cf90a7a00cc32183a10c2a078c05b49f9874204c409a84d3016e032c437c20117912176548801b004214f432146ad889a04c4223844b026a04346ab4643826204d40868a5c89a704c409a810d143102460488048892f006c24b409194f22a0c1d580911439125e0108a51021b0e8410080b68123032c56640498002024402c8049021a33ac530410d83420004048805900922a44678810d092e134c00e8d1b1409134e000803b034201ac31a866f1be6148c5494497800200ec53f8a0f14d62b1c00e84d2821b0004002885d021a21bc551410d86961ab2024c091019e2a4427c80010122015c02c8cf10342125c5298049154629ac52386d50c862b2a024ccf10122125c0008057007606840248673052a1ac4035801d003e28244ff89fd07ca12cc6e08a0c809306846788091092e294c54884f90002015c02c8643021a2994521804915510436000809100ae016401d81a1021a007403586351a8e1b8c2a38a67148a1b5455c46e3947e1b4c5424497892e2abc1a58a9c821b283c4ff8a03142a0d2c36a409199e2024408686e31545279e22382b70576112c2af85e30c091b8e5108a790342282454886ad1c2218d43378b4d14ca129c0008011000a0aec225803f09f213346a9852f0a5606540c189e715551ab61a88a1f153904360488cf1000200ec0d0810d06961ab4503801d00d618d46a389f9143a1b8c29e8a2a8dc7017450b8a1d0a32151c37149f98002017454884a70022001415d844b074e0eac3718a4909f213346a9852f0a5606540c18a4d13cf3afc2fd855e8dc712cc01d81871522004415886d31b822b3c54586e3157a2afc27c84b08dc7001476d8a908d5b12cc1a580010076001454882bd056e088c356801d140a27ec50186e107560e9c3398a1314161ac427c8edb065a190c50683ef14291ab6032800100c612cc1a5803b034201ac31a866f1a8e0cb41f686ad0dc6286a3f3ca2d09921f9c51746ad869612cc000803b034201ac31a8d47065a0fb433782b7057a088c0328063000a0eac35686e314c11ab60d0834b074e2a445a68a5b14ce) (ReplayFast.packedGroup 6 0x296e37a854a94b3116c3044a5797fa2ef40f88b20837706ec57245f3919a23dc27288f48aff14642f9456f848615fc2b785e09447087c1474277994e288c2ef82ed195e329c0a4827701721a540e8822884ef0bbc6678277028d06961148223099a069252ac2d90af61c0251eca3d0d45294e2bd860b1d5929462c88e3a949f0f441f5842d1b4129361ec844e94970b1418545bb8b0e16ea524c65f148f19240954a3f8b0228fa4fec2f5195e329c4fe4a4585fe3a2a255c269095609b2515c1d31455290e13582bf02c607440f94a3f81f628c237dc26b094e1bea51ec649025128ee38b866304e128e66538cce946f19540fb4a3381ea09b2518c42f196528be740864e843b148410e4a2d85d60bcc4ce4a2b8a4619fa50bc4c1142d289e6618308809f013c029822293ff162c08089fe944b06f40d88bea9447146474b4a21898e073a50fc107168928761eb85970ade1d024f5c2f51aee3a5a2e9c5d313d5283617a8a0c9437090c1464a1980a2045a50bc4c30c11285617a84b9022235da509c263057d28360ea822319aa02e428c8a0d0291283e02981a4941b32a474b46e786021b9a505c10704f928261718308940f16c43044a03858e0b143ff46e78a52149c37341898312280a502c5e304dd280e5ed8e3717f52806334871893ff35dc66749fd999e38ac0a349fb82c21baa4fcce9719ea05224fac1d9057d27b605a813e8cef04cc1228cb88cab19dc32a49e981e203dc00c49e78ac217224f2c2e7145209c22ddc2d70b75223e658814890e713e4103486f85aa0ae4131820490db042c095485d85720abc15e86e28fcf0ae4157826a8ebf04244ca4741848e157a37dc26b04da00d40c046ed8b3a371a375c24500311ba672686a48dcf0b5465c8ccb048e123a33fcd3705e219fa2d4c5af0b511b8611286e1045107861bd837d03c11b8e6658b49057d1b5617286d48dc301640d246d799860c3236ac2e312251b4e12382be8d5b28a469c466f99620c12326c64d0d9d020604081e08cdb03ec09f466b8a52123a2d4c5a9091d19a635483088c87338430446418a4e140a31dc111028d18d6354830c8c2b05d40e745e1891e168c0cf828e8b4716642d1848e8baf075410345c58bbe34822cac2cd1d81096e164825a86cf16041b345078596390227bc2d51ca101160228ddc89bf178427b44d3859a0e8225cc2ef1c7912de0268e26896b1bec2e085c51889032e25380ca807300e46fa44b185a63a3a24cc3711bb1125e01c8d6a88ef0bd46578ca708ed12467378d1f061d11de66781470b160404208444d860214a40cb8cd4882b11441e1846487431154768439f88aa0c246618ed0873b0efc66c437588a60b2c213846319ba3b221b5ccfb1b4208121b4c0f9027d0d9e12185ba86c7064c6b3435b88b20bfc302431d982204945c94295820e327a140c45308c508861df822084ff349c0a342718212051a110c41d08cd06862ef84651a421b6428c8caf1ac202e40a4418f88c6347c2fa418d85fa38a203dc225045201ec723410d8a2a17b206dc59b1b39032e01882010309031e1ca844e812b0a04150827e81230ebc0a24049826604d40c640278af217aa010c0570189007e00f89eb0042013c0634021952200840128055004e2a845128095074e2ab2013c027004a014c036805100aa0354223844b0042103c15b82bd044606840488a9d009229141f8887081230cfc5488341069a2884551836307522a9a013c0210342009415e8447056e112c02a806f00a601440368223081e21b44478a3f147a084450b4021804e008402a80248043007c4f5802501aa008406581a1021a02442a38a9c8123068401080d5056e014c15e804f0446111c22680511522112c0488a231436285c1a183a50daa1f9c67f40918342032c01080d5021a0adc02982bd009e088c028803b01220c540d08a910686299c5228da102ae2d341f28a0b0ce2036c51b410d856e014c15e804f044629e453d8a1d0686024603689e48043008400f89f301aa0084551801f13e62abc0488024819728cc0134091809e032a024c6ed14f5008600f802106ea27aa010ca910936007c01084c709de13ac0e1836680432a442838020807f03440e340219522007c0d082bd088e0adc15d844b044a02440108027009e0144562806d1696130c304828f082e0122013c01f13d5008600f8001021a009c01f8020821b2a4424d8da704e102464f48a7915060a5453c8a83009e3802024c87710e228e44354043826604d439f8018804327b411089ee803f2a441b580210086007c02483691dad0126548802100860cfc032839d1b420f9400080d700ae0c741a2864080870194021800100b60e7406b404380420cfc6d08a9080432a4400f836b06d200845448043003e368c548404395160004032804914c600040108091003e2a441b180428093000401d80210122007c0d08a9106b6282400e806b0c6a19bc02184c1073e016402b8a6514862aac6de818f1551010e29f8aa68043010c00e8a071522007c1b5804306d200840248bc901920e9c269404995220dac09881350219010e1b5801f15220da402480430652032433586e707562ad2024c01f09822a4427c804309360af415b80490a5e0db60648d530445012626084f9091a0122021c0011522007c1b6839f00ae016426084f90086)))) (q (q (ReplayFast.packedGroup 6 0x30225dfc457081d2c8e6058bbf03e22c8a313c2ff0c4d2ce60f58b389daf116c2274d9d85da367268ecd1d02553b5621284669da332bc69b4ecf81723b4a610cc2107ee2e5227ec4f909fa08a2764c47b1dc13b060dc8bf68d5f1b6c187456786ba361a25dc55509761abc2b344b7826e054a0abc157096d0106359863d0081100e26281cc86b3017c2018359066d3a3e28f892c963f07b458f4e8b895232ca742c4c1099a072a55ac2b9156939f629085c49cf70b9c6994a2b817e28aa73bc2d91cf5396e0838a491a71395616a8cb913ea14ba020c041036201aa5bec12716f932866e28ca0940328047394d1f88ca347c6674e5382ca2ef2728c4571c95393605782089c8f0b4c2f44e43820e0bb46cd4cb3885632ca6c6cd8d028d39062838d8d04e112e612084b89c7b08ec52546698cd21b9271dc6191d3538de21384669c570c246bacd750d4d348630c8d209c530c043014e27898a0cd2697c4671a5e2b02711cd1f08cd140e28685029c43144470bc5830bdd384e16183089c0f02fc7214d5f8c1e34ea2adc2dd0ab5307e2e78d5e8c830774320436785ae0d9a1edc2cb1d91093612683da94bf0af400f85050562082a0d0c2f5034101ee52f807a8d370b2473e42ef85de1a6a5f9c2d51ca52f7e02b8d6496af0b1c7034b5197be2d445b4821316ad2f7e5f98c1f17bd382e0068005016d381e513813c9c03114c22887ea9bff0b9c13846ff85ce1bfa6fac6db08c936766ce84649be7109c21289cc9bdb11241f54deb859a04ea6f4c2d90bdd378e15982ab04d537862338d2f061937660ad8de08cdb0b5c336457587aa376208fc3d5023d0e7e1238574836b0b341cf41b3836606d26f0c15f040d2cd6282801e95ef07b40f58b34944b0b6475f85ee8367289457b81b315c52bde5128af69b73056c6dc4ddf864e002c2474ddd950e02da054c0a9003137661228de081c7046c07141f983f205126e3c58904d515d62ba8d5c9b83109c20e8425138928ce2ba8a329b7b26bc46d84d3107936e60ae81c69b4f0bc448d4da398b631d41a58b049b3b196c0a34d9b83f2051a447c2e7111d365e1218de89123109c2128890836b2f6c57281b517f5364602b805914351bae66586eb057d2fce10a821117e5307e10c8c1e964f2c9c0f88bc09b170b9c232865b0291362651481489aef2fe45f48213188535d635f8466863b0c745744d6d884e172a6b5cbf915ca049c5b949f9994e32bc0ea82fd13f1085e17882169987134c6618a4a8743024c28583a09aaf05344104d558c7625b233dc10908420bc433d4a5b94b61c526a9cead1cee3a0a6a8c4a30a2d341e69a85ea953b090416580ed1a722a7412c46958842042433dca4904e1085e657868d0d2a050c10b827a8437148412082ef0bbe08c467a81d30e22197410d45f987a211da10dc67b0bf2341c10d4d4f8b2225b23afc1070ebd33fe1768cfe9a8f064c6e8818c9a8b150460c4a4782c2005c0088119052d156e28985770bd1093e2ad824e82230bb408849ed85b627b21b4c107148d02c616d80b106d1038602e80e08afb0bf42be4d418b4a0462693c2d305ee2b22690c2d3004d346e10c8be29a170b0c12e4d0784f2051a681cd390b1e33fe32f8691141533e617682f5133933d60e982c90c49282e1208a0a94770bd451d8e5493ff0bf40c982f506c627fc1474cf192e613944a442558cea189412a81f2821b0b740864ceb85ba15ac2f54ce185ba0afa563c083070121b62ce8ac68d131084436462f85961a0c34486950c5e10f42834cdb99b6141a13ec2cb01da09f4283455d8aba0f641274cd9952617a2654c0e504b1311617a86ac9763064c17e8a0c94c30ba453043db87b6157a5c9c2411d9d2e0e5848b8302422ec25a6c487091614aa5a5ccaf194e27e25a4c2c315812d162bc8cc4959f289c2834acd82b605740e44acb8a3e148c49f4ac98c320c4a25cc10b09712b1e2178d80958b1c44328850695830ba41844abf8d3e329c72a44b7862a12da55ec2e305d2267255cc1090255281e21e862493ef07344fb82268acb14442bb85e68ac70bfc50341fd8bda17ac286851103f911e62b1856508f119562bc85e687433a1432a83a09447064c66646278326063411382b9144512de0268627096d1c4e17e81930e26198c38b8ccf1d2e162c28c8ea08e270bd4537814701720404389818c948f0bb43468caf04f6050c0c380b904451c4e15c83628b27291c32944b985de164c38984b89553129c5544ab7833a088a55ac28304452aae12482be955300ac0c1457d995e329c4fe82b913f115b62be856d0cd52a9e3508a08954b0f4455249f985ea27e2552c58b08212a8e3278506805300a407f463b85da18ea550c651027509f6329868704b10446088827d1cb6051a54ec6870cbd2a6617c83129527082c10380311bfd2a460dc81b715ed2a1e018802f04d12a1654289e10b222772542c58f0b26276a541cd8d09a528e651c869e94ff0ba472b4a7d858a07ca335c5270cd51bee16c86fb0bdd29ee16c8ebf14f309b401a826a94e70bd40a34a7185b2161c2f74a6f85ea0522535ccb11a710cbe19783768143076c0508d7c94d314641134a6781ca04fa532c5190172089a137c0f702fb05f41374a6380ba089a530ca010bed288e2fd8a2294bf057c0ae822494bb067473a8057044d) (q (ReplayFast.packedGroup 6 0xbe43ba87730bbe004400b8117020e086c32e8a7284370bdc17c877504820b2417086850c4a096c5c7414b802a0bdc0a58d2104361e243d58151029a1e9c1ba87288437005c17b8011022e123417d84870b6e0b8410d87910b1e041c5d1421b8bbe090467a8d030ed9052e0ae80150e220b8432e814901720b842fb8311016f146466a821504262d4a021cd21002a0bdc17d82e100861dbc3ac876d1a061d6a021c561002a0aac02183110bd1010e246801505f60bdc24385b705f2141402187910fc21eac10d87828087158415585eb05f60bdc17c82e10916121c0ae85ff00861e5c3d787850592090411881d318062f6c5ff8a770552086413c86630295010e2ef80430f121dd41188e990592074c12a87108087056c2c78e390e2a19f4021815d0ee6074c1188be10439010e2c782c905de300c0f28bd0802b09a400580150022057c0b082d3057e000405b801f0a0a17bc2f6848700860c6c707404382be058416982bf003e14142f78e3b0016004400085ed0c1e12c4245848702ba056c068803b039e06ec29680430ea61d441f184271aed1fae1b88076835b2b940d68bda8e3f057c0b082d11bb22cd415f46f98a2a1b4e16e8dd88ba70b1c32b4581886e11d2146c4370c2e002c00b828d08ea110c2bc8eb50df10a362bc8617091612042f38e5f0792145a131c5791461069614681a5002e002c07f815f0022056c08b810716de2e1c0a98437173e049c56c80d1171e081458c81eb04c5069600b81a502be00440b082bf022e041c1888ba489770b0c622449585962b3a1b6c45b10d906960088017034a045c1b6810714810db600b81a5001604c414680ff0e5238143c441a5856e0574008801702c20692146c16102b61604135426982620b7c665426797a61a7a131c75901da1c7a114c88f061906961468d41051d01762d48d1480b316b4300404f87723922024c1931a1d00ee09981350032078c765402f85f20b3c18981d50cee00bc02c844b0576111c0988a5f150e09a4136807b02b605b40248ab71c3a013c01d8c1f0ba6054405780c901a6088c02e8417034a05dc11483b9112d08a61db88810fd6041c20e82ed08a6366a0d2c895113a0edc0bbcb9d16ee0484579406184523b94111405980b200bc17c82cf062629c41008a0480b332ec17c8cb903aa0b3c660820502ee01644fd80c10349016616781d505f21b4c02c80c31e8901666b08059185100be0ea82cf05f200bc4378a5f057d00be057802e8077016c0308222805f0be40ea802f194a0b3c13182bf0092013c01d816d04ce376455b81790626094406480d30446337c00f83e519f60ddc19f8d9f0b7e17445448a8d152a2a5c24a84ba805f00bc17c867703aa01ec167850509f2007c36984a506d906ee5488bfb03762ef2548ca91179606f45704a299452051a230c453084a11827aec22f1985140e0ee85029eb732c469b4f59883a118a7abcd2b0c093d562d685a7091d0a0620e828081670b7c07c80b29e8b07547a24f5383aa339c7a2c22319923d141024f518a0a29c235ec6bd070d180622d860086af115c23a86550af232cc725803706ad3d3e1738a499492051a7a6c4590c0a34ac3034e079c0e34da0ffc2c30ec507ee0fd81ff057d387e23a844319fb33f41f54041897e010470f463980f218e470845e18b0e293c53844858906090c242847b0bc13d2e16e8ceb0ab617b4287848e9a5713246954f498b3e0d6a7a3c05b066d3b8627c84cb091d373e24b8bc8841b115c106407f89f601fc1c04b698672120c1c04b6396c62da41d38c6896c70e941d48b62941f01546e7402b80563b820e1c4c70386283a747c5230a3e24ea6c8c5231d1d2ade17e81d5048632ec33b813514be2a1c00c8d91156d296617d8a5883eb05940fa40a9813e02a204dc0a501353d162538ee49af300246bc4f438a161ffa697c2c31a5d3d0634f87629e7f0efc2334f3d85d20efc28f85c48cd319a42314f3b88b21802560c2c715813ce617f86069d770bd4138841d1d753cde17b8e089e6b109c7914f2785e639f268dc2fb1e4d33565ac8d1b185530a617c8cd497c32f8410c8c289e6702ac1024dd5820e3672694c60f1a512fae2b085cc83730bd413841af9baa06bc0dc81ab17d52b261698ac88c070bec3014c1588a612425ddc1f103d630520d8cbbb177a06c457041af97b606bc5fd4f318cde37fa797c2cf17b13cb61738e3c9e5702ac09f4f298c1e043273cc2d91cf10e8616683a09e4f0b4c30783129e4b0efc71b45958a161652791c45308c13c8665887628cb70efc32d4f1f859e0c4a78ec453058e39ea78dc61317b13c2e16d8f0a9e33182c0864f178606054a35ec6bd0dbd196e20e865b1bfd3c5620e81091b353c4e17386689d833b0461b4f118db2119a230c4611e1f33741ed465b8cb61182786c65b1c6d3c2e0558cc8846f059411b8bbc9e1304bc32486a306113c1e6ff810914913c1611781d30cff02fc33f4e7f877239fa781c0ad0cd93c0674c8eff8e2e198c69b4efd815a04fa77dc2c313c92afe1748abe9df3034c77bc2df027d3bd61808cd49de702ac3364ef1859e39a2777c2d904d92afe1618abf15813bb6120859102213bae12182f705193ba605c81449dcf0ba40c74ee388b211d2770c1c503053b7e22a8e409db3116430684749843115c2064c0b9842) (ReplayFast.packedGroup 6 0x179c1558d6f0b0615c46898e1b099213fc6ef474384761e4239fc3f307de2e6a39ec1db010d1c7e5cd8ba307de2e7a38dc4c30ba213aa005c00b14611be600588628cd7002c502430780160c1a245c00b09151236005848c8a5b002c296405d80160172311c00b1dc116a60058f548b47002c695456f80163d2a0a5c00b0295121600584848137002c04d40a9801602a22b6c00b1969123e0058a24890f002c6834481801627a20fec00b03f90e46005856e851b002c3354279801615b2117c00b0b51086e005862281b7002c06d41ab8016168a0d2c00b1d7d057e0058ce882bb002c736415b8016396205ac00b1afd010e0058d34807f002c1c840198016123a00ac00b003100466cc85ea8017057400a815b035e06a400580110fd606aa00bc123171d0056021801702a600540ae815b007e28e2021c0150436057c0ad87bc802f00541468042802b005c3a280150e3e1e7c37c82e105f61cfc0a887490eaa1d4422883c31cf9005e0ae8487016a1d540d28017045e1d5c39f41a5816a1d5424382e702ba0c2c34f8caf194e17fc780873e816b121c173815d0f860c2c34f8caf016a182c0d28be30e86327c13c863b185a16743a640b5890e1f0c240860d0ea202d41df8e7a890312043a880b50ea61dcc243c15f02b60b14163873d0f7a1c6a240c753090e120427687470f8708ec00b4747984a053c26c871b0e8e0b1c4f283cb0f863b620d2c2ff034928e60af815b1b620052101c3bf0a4602fc1018d8a8b3f34e46588c9c834b34ec2cf81a48f570b0c3d54a33856e111c30347c3886a10ac3e147978d761bcc2a745d786021e5a0d8c3d1085610420d6c457154906ae0ae815b036206ac0d6417182e2175a518cce9146128ae30b85e6850f0a1c14182be8347056c00c81db1ab637ec0d14a1f84923a72505c2df0bdd099e17382671c7928160998e6d14bd27b620e8891877e3c8a440cf0f061d21ee1738a2890db3b045e4486385fa0754111819d05ba218c73681331555218e16e82fd03aa297c6888f5290bb116c2ce860b060218123cdc2c70d3e1a846578651193e048c09d40b585ce114405a8e0105be1e6c2f78d2d14e2226443d8427058628a41f48ef701a20f8c3f0cb7902422bd23d7c2fd0572092c030479b816a114470082df05ce1ebc43180ab0cda21ec709869f0d4e329c35f83bf1cde1e6a3d7c505016a114470082df05ce38f411d86a70d7e0e741df879b913638dc17288988b6f2eec59240b5860637c42db80b513da14546628e15041116de18185b68f0b0acc55a477b846228aa106c42b04191dde17b8d0e8eeb0ad442e43998c223d2203fc39900fd00ae250802a84ab0b2412a456f85fa15ba3aec2c317251c8e1768d028da7002c53d4681848e28ca309c2ed141516de2db8df105be0b9c30986a70d7e0c6c4488f3e8b6f37c416f82e70af233142db869f0c27384c796885f01f63bf22dbcdf10af2331416f82e51d5621a479686a70d7e0c6c44983bb87763b52296c45b1a32140c7aa448d88b63d54302448b88b60c1e16982fb060d0ec6125855e860f183c7ab8d2885cb182c013429d85f6184c115425b9d561a7a101c2e508760ec434086c5053a0c1a0d2c15d148d058676886d8829718347a640b785ba145472240178eba122c243815d02be05840ad825b002e0b446ec82050a0a007c1018ce10a5a0bdc188814b019202dc5b6821117e9052e1688dd90a0a007c101815f02b60814243848d0f0a1dd43de80d1034a36e42db814a8407057c0b082fb057d005e3ae86d304b61d740af815b002e080c15582e1040a022437c87bd046a1dec0db87228407141400f815f02c2338200bc25b0eba1f841018505003e057c0ad87bd0192057c0b082bf05c21ddc008801702a621b43d782ff0c1a1e6c08b8a1e90db02fc3bb47e18eba057c0ad82dd0409096e3ae848b090e05740af816102b60b746ec82050a0a007c15f83010192096a3e3c301057d1ef616d8f328ebb00543ae821b047a1cf23abc7570ec51ebe3de8cab1d3106de22a8b56835705740ad81b1035606dc571471f8e3e00523d5c2e70cde18ea299c2350a663a623d3c2411a151e7e17c871e8f2f1164303428d9cee0a323c8c3bf1e391e26163845502751e0e26d8a5b1d2d1dce2138d308edf0f2423a476d88220404514475b8c223b8a3acc2c713c91d5e34f8caf194e17fa37bc6f706191ca621085910b9119f61e48ed88bff29bc5328e968bd3193c269458f88ae10ac23a44e988423c1a258c31b09d50bbe10c821517b90aa6504869f195e0a52134c2e705861ab212dc52b044d086e10d8042843b28e4560421b9b7200540ae815f043608740668223044e0c045a6421b959a13a412d85d50ba236e4008801701aa086c08b8acd04b6174427485d51b7203540ae816102b60a3c6f1828d17ee0ef41df87c6843705740b0815b0526086c3cf826905b209aa134c28d0f4e0f145fb425b9b7200540ae815f02b603342bc8c05043a088c6f1828d1d5a054a10ec21d0eae08ec3bb421d846208d43ae421b98062e3c13c8bda829705740ad87830e7e163c5f681ab17a1010e2408db9159a121c0a5401580860054155816102b6161c135414b80ea13aa021c043002a0bec17c87850ede08c417d82f70f5e041c00b8011022e2e3a021c043002a0be40a5875705ee))) (q (ReplayFast.packedGroup 6 0x6b63bf8779035a1f8c390845b09161eec16f83af0f5a16c42b185190d6a04046c0842d0f960f14360c6c10e491ad664f86610c5a1c921d7c1071c863d3c22880e51dfa1f4a0d6c7210f1a11440a686b50f6a0b9c1df84670eaa06b41d786d904761df405c8caf0eca1be469c87a08d6b1de41e88721029a0b7c0988e210f3a116c227837b0b521f141df86b506361eca3e2c37d05be3bf40af80e5015a0f447a781010822105c1f3805500b6282c1c980d68f873c4c233479d8e4205343df82df05ce02b477e866d01ca1e641618e131e121a7c3538065195e1afc0a4846701720ed406b478d8e4205343bc83b30f7e118c36c868b08b6390c3ce85630a321c923bcc2210e421f0c3db82e7076611443e780ad0cda1de43c647c3829a1c823e0c14d0f751dfe39082211d66182c3a387db01321f7c1738a3f0f321de61df8d751c251d2e0728efc8e8f186430587be8e431c8417a87470e411c9618a83170e491d1e04c8735062a0c5c28f85f70e2a18b4392c3bf07591c8611087330e76116c39083070e591c8639d82e701321cd418a8317077e06b423383af0e4a1b6437280b906021a2c35483ad1e5a146467387208d831b04233472f8dba119a393c319062e2f1a110c10904410ece18c831708c60ecc36c829f0d311c761df877e8d9f0fa466243b386320c5c33482a5178d08861d9831506320fe436586dd04410ece04c873501321c9c1d946cd83d609621d9c14d0f710266397809902a21edc38e87bf07661ecc20f87c30d9a1b3c35b86651a721e741cc83550f751cbe215872e8d6b0c5418b83550d6a32bc3458d39075a1e7428c851f0ac61efa397c099062a0c5c0a8871d0f7e1cbc0d687790e9611cc69d85d70f3a14643a341ad85e206b23a5c15101321c7476c87be8e5f054404c83b3077a1eca1d4ce97075229ba38ec099076605443d98315062e0ef452046b986f6006204cc0990d720ecc38e87c10e96053c1e4872f05ce283c16383090f8a1a7c22b83d108ee3b643e6474b81321c741d9842b141e1f1238ec0990b7e0c5426c83bd0e3a2814239874b08520262502c0990b7e13641de871d08520c546478d9318d51c7623784710e390d5618a84d9077a0d520d8c45703611c7618a8c631b26320a04cc6b901321f4c1e48a050fc63b6435c80990fa60f241d987cb08e2163c38e4a0581320ecc50287ca93d3161c662471d8fb21c7439340998d72053c4f4843701321d6c52d87d481330f2404c4a5b879227a41d987cd150e107c52d4a878e4e296e54487da93d3296c2f889e9150e2a2630b858e950f1c9c1d98a050f89296e2f889e90832053c52d845714f7185c23a4a5b8be21ae41d98a5b150e0b1c30b810d14f62992543c733083e1cba53dc41f140a1f6a532c7cd1b4a1d8252dc7c1083e1f3a502c3bd0efd27a635c83b507921dfc3ea47a38af233f23bfc315062e296a3a7c335066e11ec0028326892b115424a471d883e10a43ec4273899e09ca35cc3b30e3a27a420c843708560c5439387c50fb20f0427284d90f460d5435a86b9195e329c3548a6f14e63a5c6678e990ea602e408085190b161dfc511874e93d30e0c0a7809890c714143cfc56114151c760a7871c8e571f6c3c68a550fb11c761c180990e3a1064393847108aa0b9c24a842b1a7a1e32393c7c31a4a37fa38ec73b07661cbc1e082e7062a0c5c3938235047a08ec392871d0e420c040ea83af0172339c0c685190e561d1e1d68cb71a711c9e1d9872f07820e0c04c845907661cbc20c83150c1a1d1c1aa84d90e6e295452284330e4e1cac3d587328e8f0b9c35a86b9195e1aa413887331a76327439546c3862a0c5c1dc86c31cad1d161dc83ac8daf08ec36b84d28e630b1c6e28506835b02fc1d7409985ce06b439887451a7a1c9c1618a470e763b6404c86ad0e551d163068a470e751cc61d987450e8e185c39885df0f9a1f8c1e084d908e60c5454f8d9315611d1e17384551a7a1cc42ef84950f311d160ad860d07661d1a0adc2b70562052a04cc60d08b20ecc17f87eb02b6181c15880990e891d2e63a8d9318b51cc622a82c713d106b639882c705ce1d2c185869f195e329c1738147020229946ff8d3908ae36040d685b10f411d2e11a877d047a08ec3a5876505ba1e1c3ea8bb1188a1e823c3c3010295186e1dc8e3e8767186c1d9843507963b64431461b886a186c1e58ed8875f0c5418b83af0291186e17383b3029e1cec163861b029234dc69c80b90f0e1ec418486a10ca21be43b884d30f3d186e1d9814f0e760b1c79043b394f6186c1d98a4714090ece73787190d523cb428f89eb062e0c5438a862d076602fc2e98107029e1d4c39087250e3a2ec43954a7b879610d40a8847508ae291c17a8a7b0cc61c5c18d8a7f0f6929ee18d8a6584e21f3a52dc6c314fd291e18a83170772290673786c38a3e1b0a51cc62d075928c63328146944f0424512c51f13d5283e6ff84210cbe1b2c3e141ad8faa1f3c0d68e72940b0c6c3da49e986320c5c34c8f4090c705443df47eb85fe052a3e1c319062a04241fc479f86361f523c8c2cf1ab11dce2678a0e8eab109c6f04753847a0c323a8c2431ddd1d3616180ed144e04e23a4c50d00311c362a8870d1d2d16de57b85b68e8f3b643a2870f000e1d1c2f582dd013235ba3a3c4591d5e344a3a2c4590bda) (q (ReplayFast.packedGroup 6 0x1da600983d91c611d9670989768e8f092467047438652105a3a0c32908251cee30e8eac8aff162c2bf82268e6f0f6c4b7473582da330410485e30fcd1cae098848110de075c67040cb9d4e032c50547278ac2397a390c193052d036e06d8e288e3b064c0e546c18492005235ec2df0c163ab42b281fd0ad61af22adc60b0ab615bc67586bd851a166c714466588a6114442446598a26143c00c447985d20b8c4cc405980b211e2001c059000518a602c86288c3f016430f462180b21882318cd3712710e2604483888c0320b428389468aa704042c58f371205149626d85528883136c3188e9287670b740a543198a4602fc69b8cb7009d0c5e67f8d3885631464152c0b9009d08862928a60840708d4101421b848627fa0d6c65d0e22333c53980998b16040479b405984421b040d6845300b21c9c231829f0db21b6c65786510276039404c85071a721e643d883b30b0e3bc43df4099854a06b4245809880b30a941e88419062e0c6422d8423094a0ac42f585710882180402c821a8883168c311840c8563116c158442388b60f442f385ed0b060ac615582b1091a3b343034319862e088436081ad06321f8c21187cd06361f542208e9b0bda1efc16e86d70ee1110611085050d790c660d686c11a7a1e6416582a50442348413180270f7e039416e82e7194208ec3b84317862e0c0c0d68099826e02640a943178d821d1c39a87bb0c1e1f8a152c72b0e3a0884390872b0832088436081ad08a60c6418b8d21054a110433286590e6e1efc6ff87da8e6f15e40d6822108a6182c172865505560b0409d80e507d6129422186050c0e13e406d42a5835a088422982a51e2a34843608221035a1f6c3db82e505ba1d0c3b4472b8e3a088436081ad08a6118c36d86510e6e0f6c3954737835a08842298727054a3c5238ec6c1035a0884229813701321cd439382a51b36054c38e81090fb51cd621382208e3b183c1c383e315851b0611081ad08a60c6418b8ec70d5d1ade02185e686ab092c4f143158b42165c00c422181320c543dc81ad04421f7c560869f194e0264110871c862b026411087df0bbe06b418c8317062a1f4422a83550882193c3328d370a0e134c3c0878f005e1daa18ac09904421f7c28f86b7062a0c5c72b87150c5a1d9235bc09904420bd43ef43558132088439b87de844302641aa87dd1a421ee417282dd0ed608ec305857914aa1e3c11087d7035a0b9c3d587a90ef61e042af8cc30fa11936125828c8abf17ac2f382ad0a221434117805d1aba0a321c3c2d30c1e17aa1aac09904421f5c0d68319062a0d543dc860f1a7a1e3c084842101da0fe4326812a86ab02641108a0f0fad088604c81ad08b60884360860f0f720b1c1aa8d190e690d561c38583070e15c439d81ad01321b0430787b9058e182c3ee822108b60a3400c87810996352435286b707a2103420c8354870f14640d680990d82183c3dc82c704421db43bc874107ae157c12587a9070e28223bcc0990eda1b0428c860f0f7217bc0d68099062e141428985110ed61f4411d845501260ee43cb838e8e8302643b686c10a3206b430787b9058e0a343c083871a91152e1eb8740870f1a9437a86a10d760264360860f0f72182c3ee81ad062e17bc282854b04761dac66287d108aa0ee41c3454b8132153c2a584d90f920c6c1dc87d08edb146404c86c10c1e1ee40d68315062e0b743b5823b05ce3cb4661869f0fa21a2c3b2c31b0f920ef41d6473b8d8206b404c860f0f720b1c29387358f021cb67ad8d488d83088422d8605056e0aac30083d10bd617b422785830ae2188c1f18dac8437181c51982ab0436113c27d85ec8443026422d85b10f520c1c3dc81ad058e0aa20d6c6c1013208843ee81ad0eca1b0404c872d0fbe116c39a813107a2113c0d684190eda16c475c81010e761ee41738a29058603ec3c7476d8e761b0404c873501f6026436087b90f52041c176878f058628a23b2c4210fad1cb6360809904421f740d6876508521cb23b2c6c10132291c3e8473b81321b040a687348e6f0c6418b85df0d311cce16d8f2a8e5b0c6c3e4471d9cde1f7a361c1d903ae38c2110c0990d821cd416f8d2105ca1ee43ef82e904421b0c3e8422181321b0469087b90e6a0b7c17287df05d215e4662876b1c7a088434f46c18d8206b420c8427083a1cdc39983d10e3a1cec1b6857914aa33f238ec6c1035a109c39b8d210e3a1cb23b0c5fb0b451c9624e849b14151b060d686c10e4a0b7c1728d2d0a0a10943e6831b0d7a1f52392c6c10e4a06b235ec31708a20f0c35e84148e4b109416f8d2d0af234843b08da106361c923b0c66d0be21c94662831b0ec21ecc3c582c914c91c96523871d0f691b060d686c10e4a1c743e04725884e06b2390c41d0fb11b0620c8427083a1f8c3ec80fb09161e4c3dd82c308b60b9c5148101020e36042d887ac8d6b0efc2f0ce231cdd08866538a7e835b06b4110851f077e1b02110c1ad0e42088404c87d7013205343dc80fb0f1e0ebe1618656835b1c8411080990efe06b43eb87df01321f7404c848b0f720b9c22d80fb0f1e0b0c18486a50d461adc32483af05ce0c24351862b01320f442f085610b9217342c584d90f9210b43b645e19dee293c50543af88b60264072812b0202041c3d485b11b020d5621683550f9103ee07d85e11ded) (ReplayFast.packedGroup 6 0x11441698d5f0f02109c23186db0dba194431584d30f36090c0d18599026a377400081151ce9068e1218d5f05a6076c0ee81a306c6012408a81130b661b4e36980148347090c21382f910d2136c6b685cd0b1615846878f370fce29e40ce811303451e062ca88f8861f03c4228804f061e109c23186dd0c560c4c017879086270be422d860f1a521814294858b0b4e1e02187c451061e041c1df8d9c861f267c3078312809f075416882f908a21be405c80c30cd63384688824902f6067c1128519009e0c3a3cdc50709a6230a3c8c6d90db632bc3288d390a0e25323bbc23103a60bc41bc85231d211ace0348ade8c7b041c524431385f60c4a259c99f096623e22e2c4d3012628da2c4c425131512ce5418d38853b114c245884e837b27643078d3b132103c60de80f10966162449a83bf053a24cc71b86d9195e357c69c890e8b131e6421d83bf0a46381a259c0f11a4206f47808933077e118671b8eab0db10dfe480850710190d7e0a6884e85e7337420a404f8db21a2c02742ef9c8620ca0bec79b05de2d541098b4e81fb162407e817c837b03c469081bd0f2211441af83c30f9237cc17985c5084a36420fdc26b0a0a007c0fd417b82ba1964105820903b2356c0bd801886e720cc26988d0834f069c206435f837a1e4422e83bf079a0d7c298851f18750d7e0de879101e205341af831906210d7e1df82d308a21f64496879f102a118417b890914e2161c12185050a263bc453c801f01ea0dfa188c8b30b2a20520dec3c301e234843c880f106221f5c21382d308a20fb43bb853101a6035406781bd17b21e820dec33f192630ac5b68b3b162e0d7c1b9803d18e63264259832d037a1acc31e8e108eef10b463e43118f2203c43d687d7084e053406983110eed1f5e22884650db2329c3eb83191d2e25023bbc7dd0fb611443eb852308ce1b7431582d30a3e20542ca8f231166242452f859904861cd443b84db1ada17342c585611c121ddc77887e714f2037408a81a28fbb14c42168c428fb7119c36c8ca708a21f64737879e8fb3058423347ad8f2214c422887ad084e30ec3ebc5230f6b12444a047ad885a30d23d0c5230a3e1e7e72189168f37305c5f8821116c91e4624580f08f03183c32c89e71c8d18e6229879a803b007431c472b8a8a1eb2132c2cb0f41032e1328a12806300c4065459985ee1e421abc2c51b490a0e30b835681c30a0c07043558b320d52024c2fd0091121617e848480770adc01d4357886e0d5a37bc2c50d33109c3344563858e29821e7c453058e19a21b6c043141508ae16c81a50bd503c61df836d045603c46f883cf08a224d407d83af12010f3e17384650dca1aa470980fb1e7a24221b6c22b01e2246c491829f88a21242115c20301e21f5c2288f01136103de3da809a81e30a7c1b680f1045624ca078c29f06da03dc17384270faa119c16082c505860b1c36c88ad1202203465780ab052a3bdc078890e86db080c07b429f81ee0b9c22884650db232bc0a3810106da1bdc22884650db232bc07b829505ce051c08086e50d520a7c1e785b105fe0b9c7098f2d1c1222921e7ce3d114d0a7e37b80f705ce114423286e50d52384c36c8caf052a1b74315845b0e56158c2d882ff05ba1464173845108ca1b943548e130db232bc0a381010d160de41d683290826105c20c83cf0d320a7c69887d5047a241c3c088748e57116c48a88fb0eaa109c3ea823d058e21ac403816d026202ac3cf87bd1dee0ae415a86090e5639540368e848457182c11582ab05c91bde07b823508a21bda3c7cd3912f503de3ec891b08a2119436d86bb01ee22a42858e5c81ef114423286d90d16116c6578d391216158c28c8379075a0ca43c78921084e16c436e864908ba054c0558ef701ca03dc095479f8b1616b42d385c90cb21e7a3ecc7db0f1e1f644d78f0d1a6d03de0808ec481e304c417f85b108b6158c1218d9701ee03c472a8d5b099a04543b5478182da343c0cc87808fb71f644bd81071a6e02fc2918d9d0cc210ec73347d988a21f5e0b084648e5f192439747d5884e38aa3e9c23b0ea912062408ef68fa3061401a80311ded1f3e50b84ea8abb157476b47cd885a36023e3c4c508190dfe16882430f2227d46ad811506fe38223c0c7c70a5d1c9600c86590f010dae67d836b040d13ae39284ea8023004474147cb8a8632123e4c425084e24aa008c0110cb10c4e16883128f8f076443947c588b617ec20b47b9833e1ee23e0c50f1c611efe22d85628f77390c4c947b98b660a4a3dbc1d7010d015602880551c95069e0d3840e8807360c20147b58226287a201c4030f1b07343c681c68f672bec5be8c488f633834206444b889615723d6c5390a86320206fc13301bd1eae5c08b0502422eaa253c20b094e08123d4c19d022a36ca2aec55d057d1e8612080ed04b91e7621389bc8f3305841874797805a0dda373c45b0a1e144c37385a91a31133e26784c306ed017e1e8840d00be36023c9c28d0a591e3e22d860b14891e3625084ea8f1700b438745cf82662932051c5cf014600523c0c1d904151dfe0ea87c68efb041c7a747798dce01ea3b6c4ff158d168608a81130029165e2d085970add1dae12182968b9f1db400a437f8b6616ac62c4315810e3ae41bf83148b2f165c2e7876a8ee32da4227476d9ab635f23b5c6591415))))) (q (q (q (ReplayFast.packedGroup 6 0x14641e18f270b2a24446b088ca84f3348449c426392063c8c407422d85ea3c520dec92301ee26da0bccd2102a5045e4a089df01ef0bc478a40f190ba1efc37e837280830ba417189928017045c23080f100161674376845b07a210bc13c83eb081a03e470185dc801705e40788461022e03dc020800b037a23b4162826e837b010423080f7022e05e41168a3f037908b6020846101ee03c40bc811700160b9c184869f195e0d5c3c0400b85be0bf409883d1085e15e41318d2d06aa03cc76484a50a2e1dd427c830f045a0674143800b01360c52137c2e70d5a264a089c5a505fa04c416b8485048628746fe87a9097a00640898391095609bc00a826b03b6032a0bcc0f1022e2174078846101ee010405881790586010408b8461089619a451f896a8cd3041c512444b947e25120bcc2e706121a7c6578ca71cde05e20dec2c5058622ea08bc0f708c206f402080f108ba19a43738427022e1d0416282c301f622ea0bcc2951325045e16f813103aa02ac369820b1dee143c3c7845b060205c40bc855d0b52037c22583811a32003408b87c50f9a37323c7c0ab1dee187439d876d87ce3122373c9910dce1d0c16181d50156167c4b4823d198222623a1c8eb058a1b9e15489908cd303dc230804101e202c433486e7058a1db422d87bf0b62146416283bf05ce08ec7968d330d3e21ec21d868b02020eb41e887428edb27643a0c2e70f391b9e47588ed05ce1c0c1df88bb05861f52334c45d01e211840de80b105be03dc09880410be218747568e830946145c0ee86e706ae23ac45d8427077e34ba07bc0f1008206f407b84610e8225ec3c7865f0d2228fc4a886130b1619a23a0c5a50cd321744d883bf1cde147c248871513d610ec3168101075a10bc3a042db89b230da07bc1bd00820b6c4d780f70f423c9207bc1bd008226bc16d88d5084e1184078845d077e119c36c86df01ee1bd44d887bf0a4e26bc09883d106e63b5c28283810eda0c4c0ed818d110d0b6e23080ab05b606f402089af084e19a44bd810705da299c5244669816203c21b1c2c708a60b9c1b186688faf037c07f47c98a0e25423d6c2c5058e1fea3d0c6d90dca32bc354878f1e5a1e023cec3bf0fa911962298e4288c306f46f8429d8c3239e20decd21029a0efc230804101e20a7423286d90db632bc69c81bd0916264a0dec1bd0f421eb40178f2f0ca20a74307879d11d91e863d087ad9abe213a3d0cf351abe25aa3cec2cd0f3911861df8041029a11823cec13b0f0b03942c38ef088c3118460a884c8f0334e44644423894a108a0b9c173039d102e3b6840b070113ee27d85168d5f1944357477980ea035a3b5c2e90d311d962a785190f7d1c0e16f81310602116c2d887bf1b2e149c0ed821f0ed21dac08a809b09010f5e1eb89e28def064c0c6822703ba37442d9852a851f064c751828f02023ba43c246e785fa3562369c2db03aa02ac253463999523bda205c1dd04490dce7418a0b0c3a15c42c1828d0f7d0c3e07c80f3010b0304061801480831054042837308a203c436c86e5195e1aa469c863900823cb4205885d061d102e1e186db0d760b6c0558cc90a0a102a31cc373010a1b646578d3907861b9435486dd0c561b6c35d80411e5a18e446784270eaa1b0620586778a0a150c5f58a0a8083021402086d9195e34e433b88c50786142c36d86bb081519de1b986398db61aec07880ab05b6332428284b38786102e2288e5c810b105404282e706e603c436c86e5195e1aa464f81491c26040405c8405081616947518dfd1c7a1d4c42f440b81e20dcc04282e70db232bc0a480b9080a327c08082fd0262010422e82df0816090c25e82bf096618742d887bf043e1daa205c0f106e61b6404280f705ce32bc0a480b9080a327c08086e50d52384c228840b0b6238f417e875310be14960c98d4d0319021620a83730082021416f8451077e14922ffc23902ca2f02292c6db0d7634b42828e5c810b021420a44b39d063b241154085877e03c436c80f70dba18ac36f86f50d160b7c17e813107a203ec05883790966116c2d887bf1dae1464293876d07020eb40428329057e1e1476244b388ba18744de879d11ba3a0c756850b0ac2128c2e683130fa2135426c888d135212360c98d8481630bf409881d50df2338405880c101861b02205c2e71c261d9437b88c2880b0bf409882db03aa02ac7858d11094e018207bc2fd195e329c5a585ff055e076c0ce815f01ee04fa1b9c0411be10d8e16386390ec505c6180845b1d3e149c24686050b4e14a40ea82dd02f219640b88cd882f30b7418081d50cee0d8c00f8a5f0a0a029c65285ef00f605e42b9828c86c70c040ea86e71bf2329405381790ef101060a68040861f124446841a38472394a020cd210081013e36c86db195e194469c8372808303c422881a3053e013c020830f084e122c17740419abe200c42d850b0786105421386d90dbe1b7434586f50c9218ac18987ef03260ac415c81db03ba37440208d670b66209408a81130da50ac60c982f9031a0ac4112404187da0ae46e88d670b16040420584050b9604ac0968c3117d22fe426c80ef00810c4e11c8524809f1144078804f061e109c17784630e060c4a187c45110620f0c6ea41a381e2114414f830f03460d8c2138e4308c61b6c3288d1b06e50d8e24584b28347) (q (ReplayFast.packedGroup 6 0x13c0208099052a0a6420e80d3025b32bc36c8f3e81a737fc6d382708063002c027804101320a5414c86d9195e37fc4a881090dba18ac324841d03e60a1c09680e500ca3bdc05580d3006223541df8bc904ae05942e6888709aa1c7214cc2df1356259417382c305ca1e744e84295829a0262137c3bf0ea9026622e809902a60104116c60f1e5d0266020804f00160264424881d1df620dc07bc2d306cd0266027800b08a603dc1168f590db21b6c65786510a0e0262116c363135503de229804105fe013c005860f05a608b47ac86d90db632bc32880f71da60dfc05c8307088e0e1c74d85710b061be43d78ec90dc508b6229888112c907ce6ff89ae813337fc4a840418132013c00589d3083a07cc4d8822d00820f3c427826f1df60b144b58ef311d908b604c804f0016274c0f989b11df60d8c4b581bd109d07ce005804f0132274c0f98993021610744c9800b13a61eec21c827f1a4227620f9c00b009e02644e9835f08a60a0478a86db05321944283813b0f0a25aa04cc09903e6013c0058a271356263417483630d5a167c299884905820b14161823d125e239c4b2889501560d520f9ca27009e0264116800b13560a54027800b03e606f44b241f385d20b7c027800b16920b0c34f86a1044232bc65386750d0a24bc0a480b10172239c0f98d2d112a14140d042958016026402789ab05d208b422e89d10c3a109c75685610a6624bc05888e70fa60b1471e8a610d4614ec719422d85e60a5404c804f083a08b416b80e502120bd4524422d845a114c41b8efb10390a5604c804f0016117430e8d3d052a114c41b884d157e207214acf5905a2337414a42f38132013c00589ab0cca3cf20c7c5870df50266027800b0132063c0278d2105e5063e4c684e51a42274204cc14d009e026411684531a42063a04cc04f0016199442480991a4e274213fc2ed0b2209fa179ca1514762642168c2d1083a3d6477386e50b1a1aa45a4896885a325944e882c30ed50a563e48836831f28ec426409985ea109c75e8375031e366c4c6809912c90a46161830484c70b4c3808d730aee365474d411781da164a027c04f04c609e4131811708a2002c32d8291052a114447882c5076e08ec73d4291882a1b646578291052b10541e18755084e1b7431586db0d761b02148c2950c6202c44cb41bd848616ea08bc263022e0efc0de427985be0b920dec451083a118c16f86dd0c921b6c35d8379050e03940de41178016045c131814d11ae142c20a86db0d7612ca08bc1171de6045c6f8804f02c3183c69e411782c2002c08b8291071211441db827885231144179841d08c61b6c3288e4312860f6c413411782c2045c1488451083a118c36c8caf05a2013c3078ed3017239c42938529090d0a46005814d08a2105436c86db195e194469c8600822f05340b084510016045c20e84630dba192420e80f71c860a1c40380ed11f5045e20a86d9195e34dc08b416182c23bcc131c2631be105860b080b102c2002c131829105e71144179831084c7346c02741618016098c0a68161071302ac228841d08c61b743248ef701ca0a1a0b0c91d02c21052131c04f001611441318389083a118c36e864901ee0a1c47e80ed10110e2616883678c1e2f62131c26308290bbe1688f1a84c7114436c86db195e194418882d11e360edc17784271a6e098a188c8390a0e254a177c73710a506f61c4813e809f013c18881bd08a2002c17783910cb623cc16284790d5a2662177c04f062206f4228800b07220bbc32d845111e60b14173869906ce277a177c00b037a0c44228865b12e20b9c177439188a2196c05582e705de19b44b842ef85de384a1c6c1b511e50d560b68d00862306f42288f3c85df1a9c35f841485af15ec3a842b1821204b2153c38515a10a7e0e8818c837b002c027829f029a26dc20e84510786117c36e86490db61aec33a86d90d8e32bc0de8f150212390c76982a30532260c05c840511ba0b7c285828701ca04fc04481f7071a08e421f888d07f6162c6a34287883a2ae213ccdd512f907ce0c9857f1a8d0686164823902ca06840f98089054e18e20fac19d00da071a0d0c23903e9045e69c8910809f11740d0815308a2002c08b841d08c61b6436f8caf0d161bd402783c31e2a03dc76982ef05c2205405c82d31a4e1be442d88030a160c4c3f78bd903260a3c15882271b8607746f2847f0a2e17ba027c451022e10742318279050e1e44017804e850f114408b841d01ee1e7a13cc451022e107423186db0ca209e41698291050e1e6a148c451083a118c36c8caf1d9e1be213cc451022e09e407b831084f3114408b841d08c61b6c328850705a209e448482879e2a0a6409d80e50b0e39a213cc45101ed045e2288855082a165436c86db11e632bc3288d390a0e26644b882f7005e090c693893b022e0bc42138d9b02023bac14884d10b6a11fc2b984f7113e13b472741a1801611740a981a108a2107423186db0db21a2c65383c305ad068622881a10786105479386d9101e32bc69c857d105906862288355050e109c1e184151e4e165436c8caf04f2068469c88ca86ab0d5420a857d0db10d5622883c3082a3c9c36c86db195e194468f8a730a0e154a18ac07506261fba16bc5df06f2147c66783ad07ea1a5a143c45108c61b6465382f51c863adc74b882d0172) (ReplayFast.packedGroup 6 0x8ec00e83b705ce0c1434f8caf082e09240d2c30108b60ebc0d286088493007405282df058a08ec1db82e706060c1434f8caf082e0c04350845f090e121429685290a4e010c2f7850504911216056851114ad105e1628d3908950ede17384a2814b0074173823b058a01ec4c78a6b0609007616f82e505be0edc77e80a5003a092c2d887bf05fe105a125c7bf04963884146441782620afc0f081db022a057a11bc23f0496088414685610a2217ba0f0c2bf043e0a5a00ec0a501f6029422d82df076e02b477e82ff026204dc03d81e1057e04a400e81438ef624f2094c77b1209007611f8f2d0d46192435086850d3e32bc2d882e701ca08ec1628237044209640808165028604ac09484290b86007459541e18262078468242378f7e16c422d83d11d9a1d9c20b40a585ce0edc79680a50d3e32bc13881bd05be3cb434f8caf05ce117c4b684850292051c05c810108a208dc44e44858ec2140c710822e814b0b9c1628f2d0d3e32bc13880a4876f0b1403d82e70ef624c4796869f13ca32bc4e785b10e06259c22f8149028e02e40808451046e225a0d2c5290a4e123c0d285110a961e4a1d7c2df0b4e16b43b087930a06144424741b990c6098203dcf17037212ac47b807b0cd2233203dc1b9095623dc03d853311620e441d788be8723090c2bd821b0df506e61db81b90476142c1628705157a1ab44ce41b983720edc1c84221997e0a420dcc1b9076e0b9c16f823b0a1601ec71e86a10cea1214121857b022609ac0b18a7d03a60882242c3b705ce38f435086850cea1a7c657807b0372169411d850b058a051c08084851d4612cc0d0870512e912ce38288a2890b1cb4110c705127d06e61db82e705be04c411d850b058a01ec71e869f0d4232bc33a8221048615ec521826b05fa058c53e81d3127e06e449b4221876e0b9c71e86a10d0a19d434f8ca7195e04dc1628271044227744b68a6f017212121dbc3030956054a188c3b7062112ae13c807a894719bc1e1c271027d0e4636b83c280f70e4403d82e7094623d44668415117e1ab432f829b14061a4452880fb11dd128e16286d7090e128c17386ad105d128e16289e505ce38f434f8caf01f604fa243c2e70d5a2522225c72d12250e46243807b0722112c47b88bf14fe086c38c83d70c69112e1818383090e0e4430e82e70dae38f434f8caf0292112c1e1c3c310b1112e05c82fd1d063ab425184fd0a2d0e461738391058a112c71e44a7916214cc47b4221844224da243c2ff00f60b9c1c18487094e1efc2d88519095623d445f83b90e0601243ff83d710ce1bfc26d86e889571efc28c850b047638f435286f508c1129e25388bf11de27940de8a02894f0b9c162850b1c7a1a7c3528caf0dea09c44b689db077221ec1898101113a064c50d448785ce0e44162850b047638f44f286a50dea02943df851908c10296396893680f70b9c161807b014a0c2434f8caf082a0dce69c8da51339029603d82c305ce0c2434f8caf014a0dcc20acd3911990dce77d82e705860c2434f8caf027e0c0435083030a1608ec124c25117fa301453b8c01003e17940a9825508be07445de855d03d201fc590413f9a722652052c2e705860c2434f8caf00f6101469c891280f70b9c24a841505fa0b0c181838305ce0dcc30e83090d421a1478b813105be3a0c75685711d92158425180430dc61dd427c823f04920974072813f014a01ea242c9dd10a223bc2fa8a731d2e142c2c581010a320684511889c88a30bf42924373882a11443df85190b620b9c16183090d4a1bd423c83731e86118223cc2e706121a7c65782fd07ae064c43d8149020202e4232cdab052d0dce18182e705860c2435286f5082a1184282837288c30ee42a7445f85be3a1c3e8445185ce0b0c18486a50dea1a8434286750d3e32bc77d885111de0ee4285823b0292153c0d080b90a323ac444e441585860b9c20a830908971a7c653872d14fe24fa110c22113b9105617384051162142c1dc823b1c7a3bec35289370dea1d92202c2c30e590fd6780885880c30ae4123806087af08f411d8866879f0c6448f43c39e861ffc11d87048623204418887fe87830c6449e41e383aa0c0416e86f90192030c0f18cc9094e344432c828d033e3bd21dbc09307230c6445843898a3a146c02c437f86f2147c30d436787820d7e26c854886ab14841bc83b906a9052e16c814a86ab02fc71f431187721dda179ccbd04c1024e22a850b0126134c71a8e7e85670acc1eb42ef845e182216bc473186d0b4629f8c568533075417e8746852b001406242638c223a920bcc109009d045e1778262809f045c2834031808202640bc80d30062013c0058295083a294c084829905a219b405581f30e850b4620e81f3135d0a664bd89e51e0e0b14072873311910a564c689ab05c61ab4162866d0156239a134c4390c6505e66f880d381320584020409980620104027800b023602640a681790c16034c0848ba482f3013c018800b01a610740848179128a25a40f9c27f0872390a0bccefb12f63bb44d740d3931a259413489aa813300c4005804f08ba05e404c841d03e6034c72d882b06ea26420f9c94508ca2072069c0ed10563bb44264099909225941ba89d0806300c40de80988063010404c82df05ca002c027804101320a5414c841d01a600c479f40d38016))) (q (ReplayFast.packedGroup 6 0x64c37b80cd092e071a094c0a10136052404b816705ea0b4c710812902b214c416480ed0a3e17dc5ff87110ca204e40f58bcf030a00d45bd40a1829202820b3c77b127d05260a6809a826f228451d889c8137025c00e89bb013604da089c669137503ee4dd84e51371026e04d809702a6090c16c801d137604c407d82fd097a05244d981130c3a08ac2d9819f1a1d052651d8391137103ee00e80fa8137007404b89bb013604de334897e817f07ac09c409b803a025c4dd809b017e054a07dc77b123d02fe00e8955137602fc2d280fa822f064c6a380cd038d03ee3bd891f0a3e0b7c1648e6f13d61c4408086750d0a3a8c44581a1026e142c0728efd135902fe16f801d12aa26ec30e8e830a0a1dec737851f195a247c38889eb017219d434281010342222c0c984510b46089a04dca271365025e00e80970136058446c409b812e058404d40a1862207f204dc09b012e00744bf82ed020e1dec48f80a1135a036c0dc89b9078626cc32f84210b221b2c1fe832b0395028600e850b0142024c41d40a1803a25fc52989b9014203ec4d940a1820e108431d827f0cba10fc21c866d0d7602241c7409b812e08b404b81bd02a5025e00e809711b222fc0a683870ffe158407b88cd03c234e204bc09b003a028404b89551292122c1c3812912da05242b080db0cbe25cc3158728812f045c1c3856109160bec0a68167012e036c09f81151336078405f413f827e26540f0c65d02871a141324097812e2b2408a814282cf20bc4288159062e164406d8856822f25fc0a9824105920b7c77e80e50ef6247c69c83171cb6036c32e89b90d0a170c12e40a18136007405089550c1e017409440a1814203dc25b411581da0b2408484210d2a013c09582a108721914323864b195e1b1c32886850dea3b4c1fd83f90272096412e83a7075607ac0f885c10a99028607b801d013620ec09882df08be3bf43bd891f01b626e408b81e102ce03940808115025619146578145017202840af41e18852072e18d89a482cf16c43df82ff0496078208bc0db13720b7c77e80e5015a0b244d98109084204ac3228647195e19d43428ed3026e02e444581670326379c06b822703960f1c29484ea8137007404d88d911d222fc0a6860f0ffe1154283864f195e34e44668d5f022e23bc47a818d821203e6210804e8137026c0c680f901da0b34049898f05da090469c865d0ca21a1411086cd02710636049896681f3007407b80931359026e00e80f90136063441d884b105e183c18883170b16180c2938e9b1aa20e1a0c6c01d013605344bf8107135a117c07c818d03ca26e4305885d02362e920f2c30112fe090408382ed0a163bb44d9845b03ca08e444583b91a720c5c330865f0b161bd4348860904f614640c3854909aa07220f2ceed1366116c18083b91a720c5c330858b0dea190a0c6c01d0605026e00e809b01f3355c4aa409b803a0dcc04d80f71075026e00e814d08be026c4dc860b1aa635ca04dc14d135a142c0f289b30f7e14641dc809b06ce152418989a509aa1234445409b8262116c3df85270ed214640a689ad0a160b7c37886f30d1619d434282a50342222c0b3818d022a076c04d801501f23bda0f2c14d135a042421081f70472222c0f282a1053e04ac1298646853f064c0728ef7019203440c68227039607742948db506d9094e35d86850772142c164825903d60e2a0f2c3b90212142c16482711492197407286bb1dee3be40448bc91cfe07941298a0683ef1084084850b029a0b2414f82a3075e191c32e86c90de604ac76980e51dee02240fb86790d3a118473f83ab08720fe21d7c50b029a0b2433a8685034207dc445808903263bdc072812b0c961bd4230830f14d10a7e08482c904e2292432e80e50cea1a1477b81a101120324445829f03ed0dce0ac8303829a0a461e789ac83d30b8c162830504421a8202ec1e90abe14342888571051a017212ac3c70ef1092619286ea846f266c1108972845f077466b422181da090409d401d803a3c5a0fec77b126107a6320855f0d6e160c294805c837306e428685110f2616a42b9854a837337a4320848f0b0a14a4296413b8d0a194409d813904b2097421e81f103d209520d2c7610a0608ba0b3c19308a21d8411341598ef6204206dc3010c16159406d81fd055a0564146850300310566305856b1a45036e241852901b505266aa8948817f266c31d89da812f1dec49b407b8a1a1444117401d803a01ec47b8669119a129c737851f0e32298435482c3061a22fc10d83d680f7007403d88e905ce02b404b8415195e1a7c709866d117d025e00e82df00f623a477e80e5012e23bc173813105fe1efc2d880bf1162069445f82c310f604040f08479046d02fe11a80bf0451025e1738271195e1a7c27488f50d7a294c45888bf046a0a4200ec07b003a09241738e3d0d3e32bc162837305be0b9c71e86a10d0a19d434f8caf1dfa039405682c506060ebc0a481470172040408281030ef60edc05080970c3a044c2d281591d4604dc1ab88a2826f06840b281b8812f039411d81371d063ab42828561012e05641218e75090105661628da512e9025e34282c50442098434d815902ce01e430f863f012d0ede1628da5127d0ebe1738e3d0d3e32bc13882c51b4a2772124c01d00f60d5c4eb40a58ef6244a00ec0a5058a) (q (ReplayFast.packedGroup 6 0x1644088823f060e111c3bf40a1814202ac008803505f200740ea814d017e037c07c82410e46275422a83691545037e008803505f200740ea814d13c2275c4ce809708aa090406f89dc81f3263c22a8b4b154502fe41780bf10b102860558035003a00440a6860f02e21d7c07d80f913aa266c05089da81f303b407c8eed062e396c2e1813e81f3263c07c899481f7215c4178eed10a102ae008803505f200740ea82dd0df2078c061866b053234440bd819f015628344ba40ab803a00440a6803503c60be40ea86f9018619ac670823f05ba0a640ae820502c602ac688817b033e2832055c85913ae115413e40358022348401a40a188aa0bb47204035806a02840558949011e25d2055c0350022053408580ab02ce04ec39180fb131d042e01a80a10022053449f885913ae2674516845510b2141c0838d8c815702fc41740a18022053424580a0806b02ac01a890512ea0bc408540fb88aa2b1474c4035815600d44eb8f01126100d6008814d015600d422a80fb0156050a07dc5070c9e329c5658e9681c3001407f40df8a0e194c34380ed0596007416e827d04ba058c2b08205040e029c3eb8a4e815700440a68d5f014300d409c80ed01422754498867b139d028622a83c1031a04a201ac84b06322042008c115002225540a9801d016225fc01a855b022500d600e80b112fe090408381d50f7a058c0558ef701ca26e407d830106d21914341812b04be170c18b401182a60454008801d0ab602ac77b81d50f7a00d4369818301620b7466480a101be19a44ba40df803a02ac0ea87bd02c63bdc07282c3048209643428aa68143156c17381d512922674161875706123bec0cb869f132a19645a585970565004600e811503aa1ef40b180b105ce02ac77b80e502b2004439d8561026e0282008c01d01563bdc0ea87bd006a1b4c0c180b102620b7422683010efe004406f824f061e339c11185fd030e06fc07080d7079a1f34083875d1746353c4b9415982620b744a482c3061204dc35085610d0a1cec12c823f0efd045608a82908293113c3e08500822b045409cc9670632241208ac1530272045400e80ab1dee039416186d51c261a84342844b0f4e1584756860b0e5a24fc62289128273054c00e811501563bdc07282c30daa384c34f86a10d461a343428649089604e408387a70c260f042e1812a826f0b0c1798308822b04dc0a489ad022a247a0a4c51f0a6629841618904826f04dc00e82dd05ca050e49f831913ad04de148813702770f044ea4137826e0b9c09c8319102212544824137803a02ac77b80e509d204a409882e7026e116c69d87bf0b620f44766852f09961f1420681010832292209cc967080a24c209bc975080a24fa094c9370632273a07cc45501f1045617a835482170d544b3410381823b0a05fc72310ad025e0858096814b0b243428e8d0c4902864b984e512e9013e076804f0255026e45189e1133a136c0c440598472059426d8058812f03b421086890b22013e02782690c8901665fd83651779007600e809700b2236469080a111ee17cc12181150135028600e88d901420be4564801d11b2028445f82d311ee23d451d85f311de1c4c43384db014a23a40a6851f1d121ffc4f58e97059603b408087110ca204e40448e2107a21ee42768a8f189a06ec0d78cd30a5603547728e631d99029645f82f5014a1ffc22a8a2f0a0d029600e814d11b1028647b809b9e0222c202cc09b00b2029417c80a10c323c7a050c09b00b2025c0508cf9017e040c094899b1a72198c38b8e568253139428f8e6f0e2a1bd4538831b0a0a05644c44103829a061469c865d0ca2139442b84d313a902fe04d8059012e028467c899d13c2041c05f858714e2141400f810307a20c6c4e583bd0852292407283eb072a0c9476d83ff1739040e2dc811b150a2e8a05fc14913ad029604d8d21014204dc052808f9a72198c38b84e51d3224f202cc0a10136025c0948d2102860684678814d19f20b2402c899b10ae34e454e80ed0cba194405f823680b30b240a682f919f20b4c272882f0f4a03b428f8e57195a27ac3888715017a02ec08186510d0a141c09c843b011e388431086290ce204ec37a87a5059207ac0f381ef04c2137c02c831b09ae350c4c4413b8592083c53a8bff0276334c11f86e3095e13340c88bda8343050c17c814d19e20b240c2872304ee215c2f489d4830b263c049882e828726744ba814d10b2050c69089e0828703b469c83171cb619742e1814282ff03b45bd416792262414391893c822b1c4c0c740a18136045405080499e5e090c169858714e2063c7788a790a0a012407a801f0b32076c00a849314b905260a6809310b1028604d8115026e053405082f704862b240d689fd0cea1bc40a48231127a29c418d85050a3e24a40acc3bd06bd05261698159059a161c5388505003e290a09bc09702cd045604d8097029204a408a813705ee208469389730e2621f411c817f12ce136c28f870d077a0c6c4af417f859a142c26985c50c9e07445a541379a4e045438982d302fe3a240d1857d0c9e0b2409b87ed01da04e4044851f13d604043dc818503d607bc5e78cf31799061652b8bff0a1a14aa0bfc71305a63a242be864f0346225c26987ec822b21644ba8d2713c2024c4eb811513ba0b4c7108975030a228c0bf81a2830b) (ReplayFast.packedGroup 6 0x17c0d089b480bf116c1e887930b4e15c402f83b10832396c4c041a1883a1cbc143419f8d9e00c20cec363100106261bd85a881031174069815303120202079c031076a02b41b0408180620b7c0698efd01e6039471080b30262109c72d81a101020c04030830f002a067422d8d050a5a1e4c3b0857114160c6c5e18393077e1f3c16d8978833b00c4069897d077e067423381011a39020607980e505be3884059813101a6020422d83d11a0a0dec1be85a9002a017c1f38a0b1d5a33140cf87bf0b422f0c31187c48103020448e41a1850e192436e83bf083506261618031015a0b7c77e80e5084e0b9c0c487d51e1202e41da8a6c833f06840cf419d834a0674081cccd0c9a040a0dec4250636269a0c8c9ed032104566f880d38062034c0a6802f0c1e0c1c06d845b037e06f4411881f022a017440b41bd81a600c430780db060e116c0df802f08a606f44b784271c8601744a341bd88a6034c01882d30c1e036c2f681bf070e1434017841d05021b7431581bd1c8601744a541bf8062183c169830708b6034c06d814d021606fc4298427077e119c36c8caf1a722f6441641bf8062034c06d810b0c1e0b4c2f6850d070e053420e8f3f0db21b74657862b037a34e402e8830837b158430785c90b1638a429480428273109c18984db0a1235b42e685550ad103de11c8e9509b60e242a840d38c1e034c03e803100160c1c086845b02721dec45e40d381a6183c183845b021a06f40a680f71a42053430782d3037a04e4409811517b2201a0decd2113da0f6c183864f08b632bc1ba86308377109c040410b82160f6a0dcc41d056103de07b880e835b1dec45b41a18ef623120cfce5b1215066e057851505ba33220cac9e509d20b043a541919df620f20c6c799124506261738d8882ff10ec703417585fa3a82061c0c30319050e05381428017094400541738b6e2f220b8c171164e07bc58f417197ae2ce460e41638312118a0b0c64f0ca237d46578ca7075104fe69b88128277040443d410f817a043c0fc412989222562088c23b047a217a081c2ff052d03f60b28dce81eb2ebc63d83f118c1030669088088093141400f80c68077015c531402f88ba0944005803b005e04a201dc0311e0600ec14e8df0807700c4128800b00761174781816302a500ee22e825100163c0c0a980490075027e18d8dc080c3076c060837d013e021a01dc45d1e06054c128800b059e0be401d811b02c215d4538858700c214140c78a7904da09ac00f80cb03b600540618159031900ee22e8f0302a6094400582f9059e0f4407a819b02ea00ec081847f01fa044409f817105760654375837d1dad040e0cd84b08077066c17c82cf02e6040c066806d01a200ec09d86eb002a1a040b8417584a2002c22e8f0302a60b3c17c80f50646066c0bf839f032103d653885870a0a143400f8061031e29e413682bf01ea076c00a80c300da06544fb406194e2141400f8e210572018406080c3049104fe0ba81c9038e1274066813e82070b3c18081730c2a07340ca803b033e091c4fd828d0205067e0cd83010dc60afc2d3821f14b105fe18085fb0b4e05fa0cdc5290b5a29620c8c28d14b10636036819500c5062655086da830b0d14632417f8eea1b820b9c07102e504fe0e181c5027d05ee5d583f718b505c615c81110ee905b6385822682cf138c273801882b333940ac822682c70b3c54c41598446334c66884cb0ee9050e0ea82d51db904fe3f382228277076c6be400b801601f409cc41d010104a6779815282271a7c3a9400b801627a4018400b80fa044c0058129026f114c3cc4129829a03de3bd87fc8017044c03e848b01023bfc005829d06363a646f9409999c6069a040c12d1a6d01f60408d2100fa241c04c890300fa045447d8a3b121203dc040409980fa02042458909029a3054402408180fa020447e80990252242403e8357168a2292094c07d06c609e4402408180fa23f41b18805120e0b7c213809908ba3bf40728f071e9e240c080810711f60efc3aa823b114a0434662861d08b616c41e883e7082101f603e829d022501f6089814d00fa204c22981610f6901f60b080d313d2109c0a6858714e21414286812905ee090c778818f01ca007c2cc808100fa095409b845308c61b6436d89fd0ca237ac4594137902a202c4fe83c51e2104a6213812908a6390c24889168253201c2728814822b042421381f2822700c47818df0822305d46e3410b88a61aba07dc2e71e61029612085df1a72029432e40f987460c8c35c40df855a376a05fc0571a120082055cb071b460d1c57e40a1806e0c9a047c00705290076039806f0029004600e80110a2a29c400e8011011e0b74057851519923ca45658531029a02ac05f817f014102fe00e86cf002102ae4828f0112e9026e6218b7b024e2be2047c01d002202bc6628153006b0fa477b40118022007401a802f002234f400e80350156004405f86190c1e3d4406f808f127e228c119809a81bf244c4cd899d110a14841198782817f037c12280be81bf1cd40b684f717e615cc2c281d9003203445108e6a817f29c42c3873509ee0574123806d0cb2066c73540ab803a0044121803505ee0b742c381fb14e102861fa8810806b054c0088ef3003900460088d210022007401a82dd015602844a4897309ca25d4307817112da)))) (q (q (ReplayFast.packedGroup 6 0x162c0d840eb9cee02ca074c2fd0436090c3f289fd0225034e56c8b9f024e2dba008c72b1ac614fc2a38c948007000c00840c18006262205ec003134902ee00188e88167000c3ff40b18006210a056c0031395029600189c8813f37fc42a408b800e00140a180c480d70c0470d405f89420702020c92d0632270a01ec5791c5e195201ac2e7146900c64fc869e805f00bc25a8c4e805f158436884b518a1002e30b856e800700bc0018c150069000e035803d0082029401a800b007a017c018819b11860b34169879505f2114c10784631c86058c36c86db0dbe1b744a680eb01ce32bc32886f50c56349c09e89771c420c6c0458963078a136404f8621000619c4377813910fe062c5ec81930dee0a3c067871b17dd029601a800b007a017c018819b11860b343ca82f908a625c420e82810212390c0b186d90db61b7c36e81f9129a03ac0738caf0ca21bd431580b91a4e04f44bb808b077e043c00186ef027221fc0c9816d051d01ae01a8453007a002c1b18128806b00d401e806b103202942138d211045029601a800b007a1ad4412406b807a00d402f803103361fcc0058357104901060058041084a029201ec06b1a42042c018803d006a109c212831b10890206740869e807b1ad401e8891006a002c419812d1a7100f635a803c80fb010c5e1406b806a37c201ec891001600d4018805f033601f441f82d31a42216c01e8855077e119c36e86490c5601ac095812f0202019404081930f720c6c3c6408190061fbc74480690bfe10b4423406b80160c6c42384d90b9a158412b85ef092e0e6c5e4403d9e7e1b7431586490dbe1bd436c8caf07da002c01a807d107e348442d803100be066c401873905fa09d41078ed3050e06e405c803d01de03a40ac83bf017618a431080f70c6e19c43f7806b0316064c1958be480fb002c01a805f0062066c40182c9077e1f0a01ac00b008200bc03e8035084a017c04080a503360d5c18d88b8814b0c6c4b14035814a017c017807d01020d5c0058041015a3bdc072819b006a1df445a403583360ba403080ad1dee057c16f845f029a002c22e80350c3a34b40fa850502220e72052c05f001601040568ef7061e066c040814d00fa00bc22e88c304763cb42cf869f129a32bc01a8c9f1bfe187408080b112e102060a6807d005e002c0208081084a0c6c4a74081805e053403e800b0082256418d894f078a178203ec07d05861d8c34f8ca714fe01f416187630d4e1afc1738d89017221ec08082a91df6002c020805f0102029418d80b10b123cfa058c42f06360bf42d28daf1b061192052c00b00820efc23384250636271a040c00b008201f416187630d4e1afc18d8df31e7d01f60a6808100160104056805f05be066c77b80e5063602c46968505077e01f417a80b3084a25e446980a5073902ce2f0807c8163002c02080ad1dee117430e80bd0eda3ab2040c08100fa002c020802f00be030405880ad00c20b7c22f80b31c423bdc2bc8d2d02be141428681f503562f0c00c80f105ea034a078c42f0b420ccc6d740d391ae222411c839c8183002c020845d0c3a00d605680351d5902f60058041084e06f2040c0c100fb0efc005804100fa053405689831dee039472d8425063626a203ec07d005e002c020805f029a02b44db8ef70336039446e845f010226f42d280bd022e223205ec8dd02ca08e407e83c701aa1acc4d440818592002c02f82fd08ba16fc2138e370c3a1b6c36e8ead0d0a192431585610256172412e84410202162c11f8721111901f60058041015a3bdc07281a080bf020402f807d017a114c0b083da817b034c02f808100fa0efc73787170e321afc3548e3703fe02f2069c05f010201f4018831b01a60b0c0ff86a714c21afc00583bb1b21034e018814d063624641df84250bc103061df8eba817b0304409408180be002c03e808102162052040c05f001601f4018814d124607fc35386bf06360efc76a892c80bf04dc780805f001600c40dd885b168a1dec401405f9e020534101800b0a4606341df817e801700bc005808101a600c406d819b00be03c411d83bf017903c61b187f2817b3c7405e40d3801600c40cd80db0102017c069845d05ce03cc460823b1e5a167c1df869f0d4a252c65786f504e203c44b740f3810209bc04082e700620b7c77e80e50016066c02f823b022206542138a49117a040408388b5032616c41878e21020502f63aa88228103034c005845d0102054a04fc105017a0512040c0d300be00c41df80db12ae38dc36c8caf1a72250c36e862b0c921b7c37a8427033622dc0568ef708be039404089530f7e146404f823910f2064c097867700ca3aa42a4409f81a60efc22e80f0810300c40568ef701ca0efc0d0400b8016017c101807c8017017c03e80d3010200c40058f190359020602f807d01a6002c0dd895680bf045413c8031013e0b0c02f808101a60644079819b033a08ec18686a10d4e194435f83db10a60aa443d845b077e20c408084670b6210646c040f385ce384c34f86a1195e19441ed813e813f017c04080d3021620f202fc03100be0b0c16f8e21026221ec08080f30832027c22d8d0503123602079c05f05861d8c35386bf00620b9c6c482df1dfa0394784846700ca03ca02fc08100620b7c7108efd01ca034c1df819f11b61dec490806102be) (q (ReplayFast.packedGroup 6 0x1060348026807f0ddc0558026806b031c3874031827204a41a0834515e9009e0208031006a04fc01f89a108aa02f401389a90c1a34f44a7807b083210ac0bc89a280f700d409f80bd004e26a43068d3d129e0104018803f13421154283864f195e116404a8d39018100fe01a813f017a009c4d4867d006a04fc05e80271352056c3068459008200c469e842b086e253c4d1803f012e03041ad8f3900f616bc1ee8ecd0d6d009e03e8027007d01f601a813f00fa16fc0b2407d804e00fc09f803500fa04fc01a80a501022682052c13f006a02f422b851f1e0232b44f589190172040417e842b0362392c19185b30b56360c3ba8222810304fc01a82f5008200c418c837f0126246405c8080812b00d409f80bd008200c423a83c9019e268418c80931232020637c88d2804f00d409f80270179017607686948083053c01a814d017900d6001814f010200c402e8095008200d44924041800601041e48ed908561064306810d00ba3c1c470877b124d0256040803100060104306805d01da025408680a511721dec47f40a5808205b40014095800601043068d3d12b5020601882c700060104306805d01021b5c45582e7046a0c2c35086510f1203b469e88b881030b741c1800300820ecc15a836a8083020402e892d046a148c0208f050cfe23940e880b680bb02b405980a5012a0b144f2805d0552030202ecd3b00ba26fa059c0030c1a0292056c003012a053c36b8030814b0b9c0408003015a025411d8a4b0d3e32bc22b82c508560f440a382a90452040406080b9081e104417e8d8302a502560408003012a23940a781d505ce00c40cd89c3014a02cc4b181b70112330444984f3047a044c5fd40b38006053c17380810336270c24a8030814b00c404080031cee12544b140958006053c180800308b200c4163860d0766052c30386051172132429382e70d6e0aa424a80c100f6237a040c5d3012a000a03eca3b134500fe03e89a7014a053c018803f0ba6273203ec151014900fe052860d014a05444d382e7007e2704052807d11c6053c1d980310602115449582350e6234f44b0407d814a025401f8093138100fe052803f02a2269a01fc0a5079200fc4e6807d0c1a163a03ec07d00620b1c06d407d829e029201fcf011256066c1ab88e2804f39dc30b84371d6a399401f80b3015a009c45c8357129d009e75a80b30c2e39dc32a8579086e00c401f80ad0102268c01382f51c8212e422a80c113420f242b2850d1c3e06ac03e80df098e176a040c4370c2e3ad401f80b3015a0ba401382c101020c2206dc9e5138902b64e380db006202b43ac89a8815b054405640db829e02b2058c109020e220a04ac14f006100fe0188ed9012a39941e4803f073203041758e77016208d40f4873108aa237a058c8b91eba256a01fc03f0162234c78c8319134102c61cc80c1007e39dc4a7824105d6074c31782650ac228ac2f582ad0556348c70d859b026e0e844d04095807e00c404a89190ab6036c4698093134102560188e771db20e6406082c705c60f2406780b10ab60c043c3826300d60abc5a3858b0446061c04a868f0d261a4432886630d460c14075827112b903ae07687890476237a058c2e31cee23fc4928455036a044439388aa806300c40bf8846806302c407588451cee206c17a80ef027620d407d80c10a6608ec709880b00621fe207dc0b101d6211473b881b027612ec41a40ef816203bc05880eb108a39dc40d82c301f602cc42040eb816205440bf884701d620d412d830c81d702c4077817f108e13940608235047608f440580eb0ff105fe058803f106a1834173817f10360b0c7098efb0d3e21043468d3b0182090408386131536162c10b806b101505fe058816d8c1a34f209dc151016103be0a8883481d72ec43f440c181d603040a7882901de0f244c283190126243446382dd0f0d03be07580c11db203bc4bc80c1029e20a416389e50856261a075c0ef12f203040a78829058e03ac4c540ef82a20302075c13b13ca03ac077898682cb25e427289a682c7151c64b41619d160c9a0afc4a9016a344c1bd832682b3301461f854718a5045602d833c8227136c26e89cd0ba62112088ccdb04c902ae05581130222045457f4153844608bc113414597f614fc62641438a7e30e209fc151000504f617e8464802f2fe400b8b72827330c45cd812515e104de2888748826337fc424412d97722c4c0908b848257358c0958c550a823132095cd63025614ec625412b8a6e358a094cb9d15e6049461a411789fe0e8a08ac11306862c2a089c0ab02220d341a08b0082230d441a78184815702ac6d1835306923172087c73f1865042e17f82ee820b0fbc1f88bb68207147c4a040fd8a3e148c49a40f78a3e148c49140f391320c6443a407d80fa0062078c2bd0d8502ce73b843307a202ca075c2e9140103a66138d45184902ce3d18282807b02cc01e81510fed00f601e880101d6200c07887f309ca1fd429980e90fe103ae40080f301d61ff2079c2e7016637fc4f2865f05360b043488a510fd61fd2075c0b30c1a02cc69d858f0fea0f243fd831905521fc41608786807b02cc07987fd01d6200c308803c81d703ac07887f281e73bec07587f2807b02cc21b858f07a20f2c1e4803c81e30b0c17380b31df6384c43d87fd0d3e04046538ccf01df) (ReplayFast.packedGroup 6 0x70679d8002837f1d6c00141b18362000a0dec58f000506ee106800283733b6400141b79966000a0d9c457000506b62158002835710dc00141a5886a000a0d0c4310005067e22c8002833b0f2c001419b8792000a0cac6110005064623a8002831b11cc001418b88da000a0c4c46b0005050e0088ec881d303a40a187cb1905061e2348002822f133477281170031061600184570b1e174404041839926321c05e8c7282ff2c5c29f8b0882f73084001414f829e000a0bcc46f000504561128115044505de0018471023f000c01f83b5023d017e2ec805e814f2e745d080a7173d05ce60c8aef015a03146128e27181d05be0028dd682db2c5464280c518e103e606880f882d70f645df416795da304c06f8c1a82ab31040608c308167127c27a407d80fa055455780b313dd055606f80a713e501f60aa89f0806301f401840bb8176235204dc10712f901c6306845900e20c34351862b0b9617342c58561013618120a6c47b029a003419c41658296328a0aacaad015a2aea073ca710b0e38ba046c15503e200f404680e70c3d058e5878c79015a03146458d9318d1058658680c518cd057630b86548207009c6438e8f0a4601ec0818c6300e2389c641415b990e2c5c64c80c51c4e31ca035c60d00d5054647988551986274a065cc7718fe032c62f414d88fa0c8c1c0414b858e0b1401e4149966e32241c28c74828b2c141538b0c8277223c37f411f807e11cc08f813b019e034c64741438a8a058a09dcb0318c631bc23780b318d504de1558da881eb03d40bd83f307de2e9a08fcb111626032c581411396c2170c5af41119966047c1f5410f821e2ba40678c06821f02f406f8ae6821b100407540f388ae341205dc0bb029e1eb4086869f194e043c0798e6f11d9043e3d6872c81e702ec45689e511ce183421180f2821b1bfc01e4105820a043410a82111719043659e8213168504165c48b9704322cfa07ec71f01fa30c41fb8c4681fb0fc408740fb893e34fa079c60d0bae01ac1468d950aae179a078c02d02c103be5968b3307e22c6a034c17302e202f40344085810a1cf2075c33f0659009e1de802681c310a4013406780ce009a06fc34f004d036e20f802681a70d2c01340cf8692009a065c347004d03161a2802681830d0c01340bd8682009a059c353004d02b61a88026814f0d34013407189b2009a017c071005d029673b8002813b020c205409b855617aa04bc9b511e20d5c4ef408f893e0282007c00f01c1022e118823b123902066c083d10f6101fe30b800280fb302c1f883ef173101c60828bb307ee3232018cb9118160fcc606402f975231941f98c6c8057101c20480c6805301c403680148023000c00882dd02d6000c008846b07be000c00883cb07920b74078836a802300c4008401386e2025a008c0031db2004404080130a2a066c726853113d200ac04a401380220b7403e80130102000c236801101a2297c16e805507a203c4016820b040a01dc2f18aa906ba32cc725820d01960a24676401380063b6401480e500260044001815100ca02b40a7807f005e26d451389bc80ff214c513885a805f029451e86fe8027000c00880130b0e020476c80ad093200bc38580948053000c040846d00220334068807e802700440688081000611b400980cd029e00a403fc02d00fd004e52f82dd00260f540a4408180220b74086808100fb01c403a807c8103000c16e85ed0a263b6400880d1005a34f40c1820503aa14c461f82d1180901fe16e807d00fe11241ea87b7003901fe16e83eb01e2178c105405f81a61f84091812515a5010e3d580b30246049c56e4011802200c61f180bc802302b400182dd1db200c406b809d015e029c03e804308da01fc2f78a7107be15c41f480f1040e2a4c04084830022017c047808b0446089c15b8ecc811735ac298808a811f35ac00f8ecd0286026a008cd6b007e07345598ecd002102061c08167089e00fc55981cc80ff04fc0188003008611b406b82dd014e02bc03e831f01123b64282850f00fe007c2278d6907a20f541e9815d00320cc4060803e808704fc01880d705ba000c05380af00fa0c7c0448ed9015a17b42f5858f0a0a143c100857107d2010c6b584cf011e030401f8ce50c4606cc11380f301023432060cd6b098e1304113809b01ee03f47478dff0cba1aec29f838a811f059c0e7408b8a72026a018c031011600c45388505003e000c4f485871a7a3b6416e846d011e09b43a88d6b1966091408d8085025214c4060408f87c235a404187c0806300c406482dd000612b40478ed9029e08140ea81d70a620314010800f025203fc6b580c18a7e026a047c0a7011d00c616e8031014e033a018c0c9015a030428a819b063637240138403004200c2060c2dd00fa0c7c06085710e4a138c01f81cd065e3392060c2dd000601f476c85ef0bd6143c23680c107d632cc6b583d507a63894042816702ee14c404040cf82de023e680808e8183141400f8003029e00dc07f83e100261f0205ec2dd0bd602de238800281672e045b8812515ad02b6732800281572e545d5853f1769029608489b50ba6277a04ac095028a0b5a04ac0a5012a2fda052c5470a7a30ea04bc1c509e5025629d8bfe810314fc2a38c4c80fb1c3c70b832680f70cac0134069964601a458e81ed166101a60f581ef17a9))) (q (q (ReplayFast.packedGroup 6 0x6e4298402781b603844da40218002003c012802d00ee001400380cd027e06fc2988061002a0f54766852b0992351c08d800d013628944db401982aa30d200bc06911ae2984479400f839e00140e1800e802716f417e8152801b00040038d8700120032007c00100a6014403680cd000e00240028709001e14c409e80110072029c0d780b0801f00140dc400d800a00bc07a85470061002600080090982126400280fb037e33cc66980f8801300040668001002602cc00380091bce0cec07e8001005a003411380130166001c0048de705260fa40728005001e001c00289390032244408980ab028218f2009c001000e0cec016800d000a06fc0098227002e3a3c03f8182802f000400380130676001403d4013819a0002004c0010932002422280051bee0004004844307d6004c00b819f000e0cec00285e3019a01ec020401981b6038449c4017800200b400680cd044d004e2608001093200240cf8445000a33cc6fb4009893e000424c800501a2004c1e98e61001228441468706801300040028013000e0f5468b802d019a0cec006822700122d440be8105017a048c5ba4009800212640e780d10026127c38d800707aa345c1e98449005a033409f833b002e008403680290146021c0ef801909c2002407e808a804303f448e823d10e1004e00084990092000424c83eb039e1754009800101a20014003833b00d20824000849907d6073c2ea80098002001401680cd001a03ec113800706760024007c02702f9002603d88ae800f00040d98007093201541e8802501e600240408ded06f6003a003c007000200b40d9805500ee07241e8802101e20094063802b802229c424b4021800e06cc000802d07a2015403b800919f60722004c1b300aa00b409a816b0b4233b2003c3d1000200b40298077000e064c0048ced032e36ec0e54009800200b40298077000e064c0cb81b301e2018400a83d90b9e0dec6dd817b039602d40884007800200b4029807703660f4404c81a7033236ea000c0050002035c6d0815d000e001400080d71b42002401f8dd30255002600380051c4e00240158c7d162203146354009800e389c002800101ae00cc6eb849f031603ec00480a9004200ec27882268043001c010804301f60014000818b01ae00cc6eb80af093e053c09f811d02c6120c0858e8f01ee052c4f24043800a000406b80331bae02bc713813f021e036c070808b11e10086002800101ae00cc6eb818b001202a40038e270236018c263811c801304cc1ea8396800f001400080d703660f44003818503a1001e08f807d072e001a000c0050192002470c805b0002001c67b8f47036634141ca812a801f130c05a4009800a032401f800f00420024021805700be127c08d80bf02ea131c0c984ee80af0324002803f001e008400480430986020c02b811b1aca046405f82fd05160f5411283eb03ba02d2041c005001e017e09480bd027101067478182805700ac06f80cf18c500ae58180bd1611002601f849f064e023c0048d79011a037c05e8ad502462b6a010c005007e03240d981bb039a0f4426180570002113c0418021005600241928d7b1b960a2c04e402b83660f44227808300ae16840af856d0221003e0078005008200fc24f81bb0e3606f2007c005008200fc015808f093e0c9c6bc805f001e2c4202fc05f003500ae0028041007e003c5758b05019200ac021c4c1000a047406a81bf07460dec2954041801e2bac0028b051c3200ae29f8b0e801f003c02080ad00863d1c064805b1c320004002800719ee059c645853900563222021c00f1e8e09cc0d840418192003c02d80011c3200146088c790a7231dc2528041008602841ca80f31e8d01060028c770192016c0008f47037a00ac020400f800a003c0628c34801f001462d800f02c2302401f80c301ab00140dc8706818714fc634400f981200142a28c5a801b014c6db4005833a00140cd80d502f2063404787b2800b030c0a78179033606740068dd31b9a0f440028dbf01ce003a006c189031a066c0ce812d028a007c0a18339066a00341e88eaf089d05160a4812d028905260968c96828b326c29e8c26825b04b429a8543185504b664c85391849030e0ce817901aa047a01dc03b0185040e08e84c70982089c0e08102819701945c180ad0259019e0de83368083019c020849b0e3606ec0338041029a019c065870f1c5a01046bc805e8197019c24c804080cf063405b8067000d0236712804280cf050c6dd40418f1605da00dc18d016e04fc0a780cb007e33ec6eb808f029a006c0198171041202ec0a28067008205245998bc9170231dc0b4808d0ccd05260b080c5070a2cba065c13f031a02dc06880cb02de33ec016870f02e2082405d814901822cbc1c28c6682df032c06680b701f62d8a065c18d016e1264065414d82860472065cc1118ea00b43878543019501ee06d8b6300f5001e003816f19ed001e3a783d1036601f4227814d064e0284002800680f7036c03d8c5a800f36fc03e80070ee1044e0898b5c826b04d466341d18366047405987c682d707343b981b0800705ac001407180e2000a035c06b0005073e3b7800282bb057400140f181e2000a0e6ce510005072e5df800281e703cc00141118222000a04ac0950005071e2c08002838b2a2400141c394f6000a005c00b0005) (ReplayFast.packedGroup 6 0x2dc00d80128017147c7378cad06f20ee438a800b1471006e019800d027e053c0088019000a07141e884770c9e36f428f8a251cde32b478084e502021c5405c800b1b0218b400d80bb123625ec17e815303260a144438039031e068c4a8401b86f21d1200ac00d000a06f4009c033027e26ac049801111ad00360008013034200140dc82c700261d8c34f8033000206840d9813f029e003401485f9000206840d9803312d60f44538858707d61414252801f0049003600882c70ec61a8432882e70ba606d424a8789001a230a009c00f0026005400782c7027e00444f28097003a08ec00d401d8ba623ca00dc033058e279400880b705ce053c002815117f22fdc10e85630b8614dc6004015801e0b9c16389e5002200542e9838c802b00cc09f80271a7a2592009c5d305ce00cc00880a500260e344e9401385ce00cc00388ed1dbe230a007c001000a00ba005c329074e000a004c03d1b4a2152003c10904cd000e00e800f000a04a4001800b000e000406680090096004c1f88be7020e00c2009c0051869002600e800f0042000c005801b0012001c000800516822e2c02383ab097e01145d686730d6203ac1f680f50bf6004c6c7400f8006002c0038001000a003c037801517ee2f9c5bb84bf009a03340688b5b165201141088079004619cc0ab86b101b2171c075401581ba000403980751432053c6b882430022063a007c01b0059000e001801b000200141b88af280070074007802100220004002803f00de01d43cb800b029e04fc0688035178a00dc01581cb0006112400a4037803a00840028001007e01d401c8bc9001603bc0f5803d0eb2218201ac41301ea00ae432823b1111003e002801d000200fc03a801100722f24005800719de03440078c35000a30f45fb8b2907de07ac432400f8002001400e803f00ea33bc0dd400b802204fc00d8007000a00d42f88af300160334007400b835200040028af3187601cc6688181005621b40058dee806b00740028035004208e40dc88dc801300140044035800a08f45fb403386360002018c4bf021900b60028af2803b006c00280b700130024584401b803601940008005173a2a2c0a781a506420c6c18f8c35024e2ddc6b883e9003a062c012cd69002213ec6f4401d800206940028036803704040328005006204a2003c005185d0006000801b003900060008359000d006e00081ab030e364c07d83dd023a006c0d684d5000a00cc004815b02da14e40b9401b8092050a003c0b7000d0026004800106e2001461f801b005a009401a402d8012000400d835d0075006e066802d00362daa016c00906e2000200dc005019a01045b3400986de001c00d80090039006e0d58005019a006c016400980a2002201bc043006e013a021c03f18fa308c29f8c93008615146484037987e04945d2803f093e053c00087b3180a037401b853f037a0c6c1f4811901fe315c08d8bdf0016090c06b8d4b09ee382a027c03f15de2c240bf8545162a010e0c8819f0e0d01062a38b5880770e9c2a38c0e806b0e9c6374009800a019a003c005037a001c0128001035600140668009005b02cc08140258036159a00ec0090001001e0008179003a009426a8007037a0cd2012c01d09aa000401284d5000e132c584853b162d007600e8b09162600b426084c5162e0e94581402d803a2c4c0168000803b000400e83e5170500b60d586aa803b00b40628ba500020f940d58121003a2dfa016c001004b0f94065400987ba00240bc8187016e001c016806d004a00d40744033816e0002018c0b7187d00ae18d81a900120002014c027035a0b0c3b1869f004e06cc2fc800105ce00a4002825113b2213c3a68011011202ec09d80b901ae01d402c889a8053009c00281c4804f009c01580291356289c4d8402b800a067c0ca81c680533bec161865713a5009e0028027005603840a7803105ce00cc0148b49157e1a8c424864901da04ec3a6812f01722a02019c027005603840a78031002202ec11d8070806320dc4d5805d021228ec178804f1362246c2c5806a8057053c0138005005626ac51d89b1005f06940dc402b804e00141738011034a02ec0dc823b02ca00a6427805d13a5009e4d78efb13a100865fb818d18090076262811c803700140de401991ba20fc04989b08017002c6da815c802f0de41d68a310d89002e260800a802b021400e400f874a0eac5ad400d8b0e03940db4007801e001c00680c51625003e6418c6301a62c22006c0c1000d00260028009016e0562004c1ab034a13ca003cc6f015a2c0a000c005000200b4004800d064e1e2c0038191033e33440a240078002001400680071b0e00543c5802d064e006c0df8cd1001d00560038001001a00143c58cfb1b0e0344034820902ba009a006c00d031600140048158801b0014004800d012a073a007c009000a04aa006c1cf000a00040038d87005a0334068814f027e14640078077004a00a47308dc91d9a005400c8021037e334466985310a56045c26481371a8e332408d800d029615d424b80168043001400080d11cc200ac003870906460082013c0db01c223c2010c00101a203340048007000a072408b8cd3091209342ac862707d2038a00cc005000204fc0038d87001200840138018805300040078025005a01dc0688005072a031c1ea8029010a)) (q (ReplayFast.packedGroup 3 0x4401e40018006053c007869f0d4a329c37a800d00260004005885a8003003c653801300220002009c0030066053c737884e8003053c001803d000206846538caf0a1608ec001814f001e0b9c000800514fe051c1dc8101062a0c72006c0330d3e32bc001814f001e04c4005809e8007003c01980130212003409f8003144a26c2001c00d0026003c019810907da04fc0a7831906f20ee4001832919ca024405c80150032248c0ea8227022a14641708016802b0ee4001832905ea147c00b40138036004c0068033027e000400280151355006e009800d027e000400280930022235c00ac1a10371004e00680150316) (ReplayFast.packedGroup 1 0x18033029e04fc0008837001e002c41f4001800a00040e28003029e0024003800c8013000c0a78011001e052c00440018006053c0008f2d001b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24326 : (runProg 6 (evenMask 217) (s24326,get4 s24326 0) p24326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h15 h28 h39 h56 h64 h72 h76 h79 h80 h88 h92 h98 h103 h106 h120 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u106 Z2361 106) 109) 126)
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s24326 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5099,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1140,Z6046,Z1140,Z1140⟩,⟨Z2222,(R (R (R Z7640 u28 28) u88 88) u92 92),Z2222,Z2222⟩,(R Z3258 u125 125)⟩,⟨⟨(R u65 Z232 65),Z5354,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1385 u28 28),(R Z6474 u88 88),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u113 Z2510 113),Z7804,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3543⟩,⟨⟨Z512,Z5512,Z512,Z512⟩,⟨(R u93 Z1594 93),Z6850,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2726 113),Z3861⟩,⟨⟨Z932,Z5660,Z932,Z932⟩,⟨(R (R Z1920 u97 97) u103 103),Z7265,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u106 Z2988 106),Z4403⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5122,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,Z6134,Z1193,Z1193⟩,⟨(R u12 Z2252 12),(R Z7671 u88 88),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3319⟩,⟨⟨Z282,Z5409,Z282,Z282⟩,⟨(R u29 Z1473 29),Z6574,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2552 113),Z3615⟩,⟨⟨(R u12 Z567 12),Z5539,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R (R (R Z6971 u28 28) u88 88) u92 92),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,(R u56 Z2796 56),Z4131⟩,⟨⟨Z984,Z5708,Z984,Z984⟩,⟨(R u98 Z1969 98),(R (R Z7347 u28 28) u92 92),(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z3033,Z4479⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5151,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1255 29),(R (R Z6250 u28 28) u92 92),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R Z7712 u28 28) u92 92),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,Z3373⟩,⟨⟨(R u72 Z329 72),Z5440,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1500,(R Z6650 u64 64),Z1500,Z1500⟩,(R u113 Z2602 113),Z3680⟩,⟨⟨(R u15 Z741 15),Z5585,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1823,Z7060,Z1823,Z1823⟩,(R u56 Z2852 56),Z4265⟩,⟨⟨Z1019,Z5758,Z1019,Z1019⟩,⟨(R u56 Z2042 56),(R Z7505 u88 88),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3054,Z4555⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5316,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1333 u28 28),(R Z6402 u88 88),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R (R Z2457 u16 16) u47 47),Z7774,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3464⟩,⟨⟨(R u65 Z446 65),Z5467,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1553,(R (R Z6795 u28 28) u92 92),Z1553,Z1553⟩,Z2663,Z3762⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5614,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1850,(R (R Z7126 u28 28) u92 92),Z1850,Z1850⟩,Z2946,Z4331⟩,⟨⟨Z1091,Z5867,Z1091,Z1091⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z7576 u88 88),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,(R u45 (R u29 Z3125 29) 45),Z4726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5104,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1144 u88 88),Z6066,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2233,(R Z7653 u88 88),Z2233,Z2233⟩,(R Z3263 u125 125)⟩,⟨⟨Z247,Z5367,Z247,Z247⟩,⟨Z1405,(R (R Z6498 u28 28) u92 92),Z1405,Z1405⟩,⟨(R u113 Z2515 113),Z7818,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3569⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5520,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z6862 u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u56 Z2747 56),Z3868⟩,⟨⟨Z941,Z5667,Z941,Z941⟩,⟨(R Z1946 u34 34),(R Z7320 u88 88),(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R u106 Z2992 106),Z4422⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5128,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1198 u88 88),Z6150,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u12 Z2262 12),(R Z7683 u88 88),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3327⟩,⟨⟨(R u72 Z286 72),Z5420,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6594,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u113 (R u98 Z2556 98) 113),Z3619⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5546,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1765,(R (R Z6984 u28 28) u92 92),Z1765,Z1765⟩,Z2831,Z4142⟩,⟨⟨Z989,Z5716,Z989,Z989⟩,⟨(R u39 Z1987 39),Z7364,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z3038,Z4495⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5159,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),Z6278,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z7717 u28 28) u64 64) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3434⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5445,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1505 29),Z6662,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2612 113),Z3718⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z5593,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨Z1827,(R (R Z7084 u28 28) u92 92),Z1827,Z1827⟩,(R (R u56 Z2861 56) u64 64),Z4278⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5780,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u72 Z2071 72),(R (R Z7514 u28 28) u92 92),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R (R Z3075 u28 28) u64 64),Z4571⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5326,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1354 u92 92),Z6422,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u80 Z2468 80),Z7778,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3489⟩,⟨⟨(R u12 Z462 12),Z5476,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1557 29),(R Z6821 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2674,Z3793⟩,⟨⟨Z906,Z5622,Z906,Z906⟩,⟨(R u98 Z1856 98),Z7154,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R (R Z2971 u42 42) u62 62),Z4347⟩,⟨⟨Z1101,(R Z5982 u88 88),Z1101,Z1101⟩,⟨(R u106 (R u98 Z2182 98) 106),(R (R Z7581 u28 28) u92 92),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,(R u126 (R Z3206 u125 125) 126),Z5078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5110,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1154,Z6082,Z1154,Z1154⟩,⟨Z2238,(R Z7660 u88 88),Z2238,Z2238⟩,Z3296⟩,⟨⟨Z265,Z5379,Z265,Z265⟩,⟨(R Z1409 u92 92),(R (R Z6514 u28 28) u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2524 49),(R Z7826 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3575⟩,⟨⟨(R u15 Z531 15),Z5526,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u80 Z1642 80),(R Z6868 u64 64),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u126 Z2777 126),Z3882⟩,⟨⟨Z962,Z5677,Z962,Z962⟩,⟨(R Z1950 u34 34),(R Z7334 u88 88),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z3009,Z4458⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5135,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 Z1205 56),Z6178,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2273,(R (R Z7698 u28 28) u92 92),Z2273,Z2273⟩,Z3339⟩,⟨⟨Z290,Z5426,Z290,Z290⟩,⟨(R u93 Z1487 93),Z6607,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2577 49),Z3649⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5554,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1801,Z7004,Z1801,Z1801⟩,(R (R Z2837 u103 103) u120 120),Z4155⟩,⟨⟨Z995,Z5724,Z995,Z995⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z7376 u64 64),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,Z3044,Z4511⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5178,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,(R Z6354 u88 88),Z1307,Z1307⟩,⟨(R u45 Z2331 45),(R (R Z7721 u28 28) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3452⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5453,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1528 93),Z6724,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2616 113),Z3733⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5599,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1837,Z7100,Z1837,Z1837⟩,(R (R u56 Z2865 56) u64 64),Z4294⟩,⟨⟨Z1042,Z5804,Z1042,Z1042⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z7520 u28 28) u92 92),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3083,Z4603⟩⟩,⟨⟨⟨(R u72 Z179 72),Z5334,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1358,Z6442,Z1358,Z1358⟩,⟨(R u80 Z2480 80),(R Z7790 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3500⟩,⟨⟨Z491,Z5496,Z491,Z491⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z6830 u28 28) u92 92),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,Z2678,Z3826⟩,⟨⟨Z922,Z5642,Z922,Z922⟩,⟨(R u98 Z1860 98),Z7180,(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R u126 (R u106 Z2978 106) 126),Z4367⟩,⟨⟨Z1114,Z6002,Z1114,Z1114⟩,⟨Z2198,Z7608,Z2198,Z2198⟩,Z3211,Z5088⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z5116,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1167,Z6114,Z1167,Z1167⟩,⟨Z2242,(R (R Z7666 u64 64) u88 88),Z2242,Z2242⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z270 u8 8),Z5387,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1468 29),(R (R (R Z6530 u28 28) u64 64) u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2531 49),(R Z7839 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3595⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z5532,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6921 u28 28) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2787,Z3886⟩,⟨⟨Z971,Z5697,Z971,Z971⟩,⟨Z1960,(R Z7341 u88 88),Z1960,Z1960⟩,Z3029,Z4467⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5142,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u56 Z1214 56),Z6210,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u45 Z2298 45),(R (R Z7707 u28 28) u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3353⟩,⟨⟨Z300,Z5433,Z300,Z300⟩,⟨(R u93 Z1493 93),Z6622,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2588 49),Z3660⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5574,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7017,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u56 Z2844 56),Z4185⟩,⟨⟨Z1002,Z5744,Z1002,Z1002⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z7387 u64 64),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,Z3048,Z4535⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5186,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1328 u28 28),Z6378,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2411 109),(R (R Z7730 u28 28) u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3458⟩,⟨⟨Z406,Z5459,Z406,Z406⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z6768 u28 28) u92 92),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u56 Z2645 56),Z3758⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5607,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u98 Z1846 98),(R (R Z7117 u64 64) u88 88),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u113 Z2928 113),Z4318⟩,⟨⟨(R u93 Z1077 93),Z5815,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2122 109),Z7553,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3095,Z4683⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5341,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1380,(R Z6458 u88 88),Z1380,Z1380⟩,⟨(R u49 Z2505 49),Z7799,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3533⟩,⟨⟨(R u106 Z503 106),Z5507,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1581 93),(R (R Z6835 u28 28) u92 92),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2708 113),Z3843⟩,⟨⟨Z927,Z5653,Z927,Z927⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7241 u28 28) u92 92),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u126 (R u106 Z2984 106) 126),Z4379⟩,⟨⟨Z1121,(R Z6026 u64 64),Z1121,Z1121⟩,⟨(R Z2211 u47 47),(R (R (R Z7636 u28 28) u88 88) u92 92),(R Z2211 u47 47),(R Z2211 u47 47)⟩,(R Z3237 u47 47),Z5092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5101,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1141,Z6050,Z1141,Z1141⟩,⟨Z2224,(R (R (R Z7641 u28 28) u88 88) u92 92),Z2224,Z2224⟩,(R Z3259 u125 125)⟩,⟨⟨(R u65 Z233 65),Z5357,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1400,(R Z6478 u88 88),Z1400,Z1400⟩,⟨(R u113 Z2511 113),(R Z7807 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3563⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z5515,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1606,(R Z6855 u64 64),Z1606,Z1606⟩,(R Z2731 u125 125),Z3863⟩,⟨⟨Z933,Z5662,Z933,Z933⟩,⟨Z1924,(R Z7271 u64 64),Z1924,Z1924⟩,(R u126 (R u106 Z2989 106) 126),Z4410⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5124,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1195 u88 88),Z6138,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2259,(R (R Z7672 u64 64) u88 88),Z2259,Z2259⟩,Z3320⟩,⟨⟨Z283,Z5411,Z283,Z283⟩,⟨(R u29 Z1474 29),Z6578,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2553 113),Z3616⟩,⟨⟨(R u12 Z569 12),Z5541,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z6973 u88 88),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,(R u56 (R u39 Z2797 39) 56),Z4134⟩,⟨⟨Z985,Z5711,Z985,Z985⟩,⟨(R Z1974 u110 110),(R (R Z7351 u28 28) u92 92),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3034,Z4491⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5152,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),Z6258,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2318 109),(R (R Z7714 u28 28) u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3375⟩,⟨⟨(R u72 Z332 72),Z5442,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1501 29),(R Z6651 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2603 113),Z3684⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z5587,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1824,Z7064,Z1824,Z1824⟩,(R u56 Z2853 56),Z4266⟩,⟨⟨Z1025,Z5760,Z1025,Z1025⟩,⟨(R u56 Z2044 56),(R Z7506 u88 88),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3055,Z4566⟩⟩,⟨⟨⟨Z139,Z5318,Z139,Z139⟩,⟨Z1341,(R (R Z6406 u28 28) u92 92),Z1341,Z1341⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7775 u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3465⟩,⟨⟨Z455,Z5470,Z455,Z455⟩,⟨(R u29 Z1554 29),(R (R Z6807 u28 28) u92 92),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2664,Z3763⟩,⟨⟨Z883,Z5616,Z883,Z883⟩,⟨Z1852,Z7138,Z1852,Z1852⟩,Z2950,Z4334⟩,⟨⟨Z1095,Z5954,Z1095,Z1095⟩,⟨(R u106 (R u98 Z2176 98) 106),(R (R Z7577 u64 64) u88 88),(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,(R u126 Z3195 126),Z4727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5105,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1145 u88 88),Z6070,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2235,(R Z7655 u88 88),Z2235,Z2235⟩,(R u126 Z3291 126)⟩,⟨⟨Z255,Z5368,Z255,Z255⟩,⟨Z1406,(R (R Z6502 u28 28) u92 92),Z1406,Z1406⟩,⟨(R u113 Z2517 113),Z7819,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3570⟩,⟨⟨(R u12 Z522 12),Z5521,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6863,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u56 Z2750 56),Z3875⟩,⟨⟨Z957,Z5671,Z957,Z957⟩,⟨(R Z1947 u34 34),Z7324,(R Z1947 u34 34),(R Z1947 u34 34)⟩,Z2999,Z4431⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5129,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1199 u88 88),Z6154,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2269 106),(R (R Z7684 u64 64) u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3333⟩,⟨⟨(R u72 Z287 72),Z5421,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1484 93),(R Z6598 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2557 113),Z3620⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z5548,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u39 Z1770 39),(R (R Z6990 u28 28) u92 92),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R (R Z2834 u103 103) u120 120),Z4143⟩,⟨⟨Z990,Z5719,Z990,Z990⟩,⟨(R u39 Z1996 39),Z7370,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3041,Z4502⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5160,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1293 93),Z6286,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2324 109),(R (R Z7718 u28 28) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3436⟩,⟨⟨(R u72 Z383 72),Z5448,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1506 29),Z6666,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2613 113),Z3719⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z5595,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1828,Z7089,Z1828,Z1828⟩,(R (R u56 Z2862 56) u64 64),Z4279⟩,⟨⟨(R Z1038 u88 88),Z5782,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u72 Z2074 72),(R (R Z7516 u28 28) u92 92),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R (R Z3077 u28 28) u64 64),Z4579⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5328,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1355 u92 92),Z6426,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u80 Z2470 80),(R Z7781 u64 64),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3491⟩,⟨⟨(R u12 Z470 12),Z5478,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1564 29),(R Z6822 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2675 u120 120),Z3794⟩,⟨⟨Z907,Z5624,Z907,Z907⟩,⟨(R u98 Z1857 98),(R Z7162 u64 64),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u126 Z2973 126),Z4351⟩,⟨⟨Z1107,(R (R Z5986 u28 28) u92 92),Z1107,Z1107⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z7582 u28 28) u92 92),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R u126 (R (R Z3207 u110 110) u125 125) 126),Z5079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5112,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1155,Z6086,Z1155,Z1155⟩,⟨Z2239,(R Z7661 u88 88),Z2239,Z2239⟩,Z3297⟩,⟨⟨Z267,Z5381,Z267,Z267⟩,⟨(R Z1410 u92 92),(R (R Z6518 u28 28) u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2526 49),(R Z7829 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3578⟩,⟨⟨Z554,Z5527,Z554,Z554⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6873 u64 64),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,(R u126 Z2778 126),Z3883⟩,⟨⟨Z967,Z5679,Z967,Z967⟩,⟨Z1953,(R Z7335 u88 88),Z1953,Z1953⟩,Z3018,Z4459⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5137,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u56 Z1208 56),(R (R Z6190 u28 28) u92 92),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2274,(R (R Z7703 u28 28) u92 92),Z2274,Z2274⟩,Z3341⟩,⟨⟨Z291,Z5430,Z291,Z291⟩,⟨(R u93 Z1489 93),Z6610,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2578 49),Z3651⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5556,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1811,Z7009,Z1811,Z1811⟩,(R (R Z2838 u103 103) u120 120),Z4167⟩,⟨⟨Z996,Z5738,Z996,Z996⟩,⟨(R (R u39 Z2003 39) u47 47),Z7377,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,Z3045,Z4515⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5180,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1315,(R (R Z6358 u28 28) u92 92),Z1315,Z1315⟩,⟨(R u45 Z2333 45),(R (R (R Z7722 u28 28) u64 64) u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3454⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5454,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z6753 u28 28) u92 92),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u113 Z2617 113),Z3735⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z5602,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨Z1838,(R Z7106 u64 64),Z1838,Z1838⟩,(R (R u56 Z2866 56) u64 64),Z4302⟩,⟨⟨(R u29 Z1044 29),Z5806,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z7533,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3086,Z4611⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5335,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1359 u92 92),(R Z6446 u64 64),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u80 Z2481 80),(R Z7793 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3505⟩,⟨⟨(R u106 Z492 106),Z5498,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1568 29),(R (R Z6831 u28 28) u92 92),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2679 u120 120),Z3827⟩,⟨⟨Z923,Z5644,Z923,Z923⟩,⟨Z1861,(R (R (R Z7227 u28 28) u88 88) u92 92),Z1861,Z1861⟩,(R u126 Z2979 126),Z4370⟩,⟨⟨Z1117,Z6006,Z1117,Z1117⟩,⟨Z2199,Z7614,Z2199,Z2199⟩,(R (R Z3232 u47 47) u64 64),Z5089⟩⟩⟩,⟨⟨⟨⟨Z35,Z5117,Z35,Z35⟩,⟨Z1170,Z6118,Z1170,Z1170⟩,⟨Z2248,(R Z7667 u88 88),Z2248,Z2248⟩,(R u126 Z3306 126)⟩,⟨⟨(R u72 Z275 72),Z5389,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1469 29),(R (R (R Z6531 u28 28) u64 64) u92 92),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2549 113),(R Z7845 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3596⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z5533,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z6924,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,(R u56 (R u39 Z2790 39) 56),Z4126⟩,⟨⟨Z972,Z5699,Z972,Z972⟩,⟨(R u98 Z1962 98),(R (R Z7344 u28 28) u92 92),(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z3030,Z4470⟩⟩,⟨⟨⟨Z88,Z5143,Z88,Z88⟩,⟨(R u56 Z1216 56),Z6238,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u45 Z2299 45),(R (R Z7708 u28 28) u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3357⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z5434,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u93 Z1494 93),Z6630,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2589 49),Z3672⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5576,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R Z1815 u97 97),(R Z7033 u64 64),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u56 Z2846 56),Z4187⟩,⟨⟨Z1005,Z5746,Z1005,Z1005⟩,⟨(R u39 Z2035 39),(R (R Z7490 u28 28) u92 92),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3050,Z4543⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5191,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1329 u28 28),Z6382,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2420 109),Z7769,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3460⟩,⟨⟨(R u1 Z408 1),Z5461,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1534 93),Z6770,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u56 Z2646 56),Z3759⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5608,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u98 Z1847 98),(R (R Z7120 u28 28) u92 92),(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u113 Z2934 113),Z4322⟩,⟨⟨(R u93 Z1082 93),Z5854,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2128 109),(R (R (R Z7567 u28 28) u88 88) u92 92),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3099,Z4691⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5343,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1381 u28 28),(R Z6462 u88 88),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u113 Z2506 113),Z7801,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3538⟩,⟨⟨(R u106 Z504 106),Z5509,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1583 93),(R (R (R Z6838 u28 28) u64 64) u92 92),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2713 113),Z3847⟩,⟨⟨Z928,Z5654,Z928,Z928⟩,⟨(R u109 Z1905 109),(R (R Z7244 u28 28) u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u126 Z2985 126),Z4386⟩,⟨⟨Z1128,Z6030,Z1128,Z1128⟩,⟨(R Z2212 u47 47),(R (R (R Z7637 u28 28) u88 88) u92 92),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3242,Z5093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5102,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1142 u88 88),(R Z6054 u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2225,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u92 92),Z2225,Z2225⟩,(R Z3260 u125 125)⟩,⟨⟨(R u65 Z239 65),Z5358,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1401,(R Z6486 u88 88),Z1401,Z1401⟩,⟨(R u113 Z2512 113),(R Z7811 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3564⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z5516,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R (R Z1627 u16 16) u28 28),Z6856,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,Z2734,Z3864⟩,⟨⟨Z934,Z5663,Z934,Z934⟩,⟨Z1940,(R Z7282 u64 64),Z1940,Z1940⟩,(R u126 Z2990 126),Z4418⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5126,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1196 u88 88),Z6142,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u12 Z2260 12),(R (R Z7677 u64 64) u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3323⟩,⟨⟨(R u72 Z284 72),Z5418,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u29 Z1476 29),Z6582,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 (R u98 Z2554 98) 113),Z3617⟩,⟨⟨(R u12 Z574 12),Z5542,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z6974 u88 88),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,(R u39 Z2807 39),Z4135⟩,⟨⟨Z986,Z5712,Z986,Z986⟩,⟨(R u39 Z1983 39),(R (R (R Z7352 u28 28) u64 64) u92 92),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z3035,Z4493⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5154,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),Z6262,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2319 109),(R (R Z7715 u28 28) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3432⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z5443,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1502 29),Z6654,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2604 113),Z3688⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z5589,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨Z1825,(R Z7067 u64 64),Z1825,Z1825⟩,(R u56 Z2856 56),Z4270⟩,⟨⟨Z1031,Z5776,Z1031,Z1031⟩,⟨(R u56 Z2047 56),(R Z7508 u88 88),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3060,Z4567⟩⟩,⟨⟨⟨Z141,Z5321,Z141,Z141⟩,⟨Z1350,Z6414,Z1350,Z1350⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7776,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3467⟩,⟨⟨Z459,Z5472,Z459,Z459⟩,⟨(R u29 Z1555 29),(R (R (R Z6818 u28 28) u88 88) u92 92),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2669,Z3764⟩,⟨⟨Z894,Z5619,Z894,Z894⟩,⟨Z1854,Z7148,Z1854,Z1854⟩,Z2961,Z4335⟩,⟨⟨Z1096,Z5974,Z1096,Z1096⟩,⟨(R u106 (R u98 Z2177 98) 106),(R (R Z7579 u28 28) u92 92),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,(R u126 Z3199 126),Z5073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5106,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1147 u88 88),Z6074,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2236,(R Z7658 u88 88),Z2236,Z2236⟩,(R u126 Z3293 126)⟩,⟨⟨Z256,Z5372,Z256,Z256⟩,⟨(R Z1407 u92 92),(R (R Z6506 u28 28) u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2519 113),Z7821,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3572⟩,⟨⟨(R u15 Z525 15),Z5522,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6864,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u126 Z2768 126),Z3880⟩,⟨⟨Z959,Z5674,Z959,Z959⟩,⟨Z1948,Z7328,Z1948,Z1948⟩,Z3005,Z4447⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5132,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1200,Z6162,Z1200,Z1200⟩,⟨(R u106 Z2270 106),(R (R Z7687 u64 64) u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3335⟩,⟨⟨(R u72 Z288 72),Z5422,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1485 93),Z6602,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 (R u98 Z2558 98) 113),Z3642⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5550,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1789,Z7001,Z1789,Z1789⟩,(R Z2835 u120 120),Z4147⟩,⟨⟨Z992,Z5720,Z992,Z992⟩,⟨(R (R u39 Z1998 39) u47 47),Z7373,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,Z3042,Z4503⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5162,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1299 93),(R Z6290 u64 64),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2326 109),(R (R Z7719 u28 28) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3439⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5449,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1508 29),Z6678,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2614 113),Z3721⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5597,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1835,Z7091,Z1835,Z1835⟩,(R u56 Z2863 56),Z4290⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z5787,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7517 u28 28) u92 92),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R (R Z3078 u28 28) u64 64),Z4587⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5330,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1356 u92 92),Z6430,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u80 Z2471 80),Z7785,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3495⟩,⟨⟨(R u12 Z471 12),Z5480,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z6823 u88 88),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,(R Z2676 u120 120),Z3806⟩,⟨⟨Z920,Z5638,Z920,Z920⟩,⟨(R u98 Z1858 98),(R Z7169 u64 64),(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R u106 Z2975 106),Z4358⟩,⟨⟨Z1108,Z5994,Z1108,Z1108⟩,⟨Z2189,(R (R Z7586 u28 28) u92 92),Z2189,Z2189⟩,(R u126 (R (R Z3208 u110 110) u125 125) 126),Z5083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5114,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1158,Z6094,Z1158,Z1158⟩,⟨Z2240,(R Z7662 u88 88),Z2240,Z2240⟩,Z3300⟩,⟨⟨(R Z268 u8 8),Z5384,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1411 u92 92),(R (R Z6522 u28 28) u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2527 49),Z7833,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3589⟩,⟨⟨Z558,Z5529,Z558,Z558⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6877 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u126 Z2780 126),Z3884⟩,⟨⟨Z968,Z5693,Z968,Z968⟩,⟨(R u98 Z1956 98),(R Z7336 u88 88),(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z3026,Z4465⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5138,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 Z1210 56),Z6198,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u106 Z2279 106),(R (R Z7705 u28 28) u92 92),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3351⟩,⟨⟨Z293,Z5431,Z293,Z293⟩,⟨(R u93 Z1490 93),Z6614,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2579 49),Z3652⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5558,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7011,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u56 Z2841 56),Z4171⟩,⟨⟨Z999,Z5740,Z999,Z999⟩,⟨Z2030,Z7379,Z2030,Z2030⟩,Z3046,Z4519⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5182,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1316,Z6366,Z1316,Z1316⟩,⟨(R u45 Z2338 45),(R (R Z7723 u28 28) u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3455⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z5455,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1531 93),Z6755,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2628,Z3741⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5603,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1839 u34 34),(R Z7110 u88 88),(R Z1839 u34 34),(R Z1839 u34 34)⟩,(R u49 Z2895 49),Z4310⟩,⟨⟨(R u93 Z1070 93),Z5808,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z7534,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z3089,Z4619⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5337,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1360,(R (R (R Z6450 u28 28) u88 88) u92 92),Z1360,Z1360⟩,⟨(R Z2482 u110 110),Z7797,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3528⟩,⟨⟨(R u106 Z495 106),Z5500,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z6832 u28 28) u92 92),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,(R Z2680 u120 120),Z3829⟩,⟨⟨Z924,Z5646,Z924,Z924⟩,⟨Z1864,(R (R Z7239 u28 28) u92 92),Z1864,Z1864⟩,(R u106 Z2982 106),Z4374⟩,⟨⟨Z1118,Z6014,Z1118,Z1118⟩,⟨Z2203,(R Z7629 u64 64),Z2203,Z2203⟩,(R (R Z3234 u47 47) u64 64),Z5090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5118,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1172,(R Z6122 u88 88),Z1172,Z1172⟩,⟨(R u12 Z2249 12),(R Z7668 u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u72 Z276 72),Z5403,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1470 29),Z6570,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2550 113),Z3613⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z5536,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u98 Z1751 98),Z6950,(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u56 (R u39 Z2793 39) 56),Z4127⟩,⟨⟨Z979,Z5701,Z979,Z979⟩,⟨(R u98 Z1963 98),(R (R Z7345 u28 28) u92 92),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3031,Z4471⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5145,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u56 Z1219 56),Z6242,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u45 Z2300 45),(R (R Z7710 u28 28) u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3359⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z5437,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u93 Z1496 93),Z6638,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2590 49),Z3675⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5578,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7055,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u56 Z2847 56),Z4254⟩,⟨⟨Z1008,Z5751,Z1008,Z1008⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R (R Z7501 u28 28) u88 88) u92 92),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,Z3051,Z4550⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5313,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1330 u28 28),Z6386,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2435,Z7770,Z2435,Z2435⟩,Z3462⟩,⟨⟨(R u65 Z434 65),Z5463,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6771,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u56 Z2647 56),Z3760⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5611,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u98 Z1848 98),(R (R Z7121 u28 28) u92 92),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u113 Z2939 113),Z4326⟩,⟨⟨(R u93 Z1083 93),Z5856,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u106 (R u98 Z2164 98) 106),(R Z7570 u88 88),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,(R Z3102 u92 92),Z4699⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5347,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1383 u28 28),(R Z6466 u88 88),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u113 Z2507 113),(R Z7802 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3540⟩,⟨⟨(R u106 Z505 106),Z5510,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1590 93),Z6848,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2714 113),Z3854⟩,⟨⟨Z929,Z5657,Z929,Z929⟩,⟨(R u109 Z1906 109),(R (R (R Z7247 u28 28) u64 64) u92 92),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u106 Z2986 106),Z4387⟩,⟨⟨Z1131,Z6034,Z1131,Z1131⟩,⟨(R Z2214 u47 47),(R (R (R Z7638 u28 28) u88 88) u92 92),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3245,Z5096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5103,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1143 u88 88),(R (R Z6058 u28 28) u92 92),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2230,(R Z7652 u88 88),Z2230,Z2230⟩,(R Z3261 u125 125)⟩,⟨⟨Z244,Z5364,Z244,Z244⟩,⟨Z1403,(R (R Z6490 u64 64) u88 88),Z1403,Z1403⟩,⟨(R u113 Z2514 113),(R Z7814 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3566⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5518,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6857,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u56 Z2746 56),Z3866⟩,⟨⟨Z936,Z5666,Z936,Z936⟩,⟨(R Z1945 u34 34),(R (R Z7309 u28 28) u92 92),(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R u126 (R u106 Z2991 106) 126),Z4419⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5127,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1197 u88 88),Z6146,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u12 Z2261 12),(R (R Z7681 u64 64) u88 88),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3325⟩,⟨⟨(R u72 Z285 72),Z5419,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1477 29),Z6586,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2555 113),Z3618⟩,⟨⟨(R u12 Z580 12),Z5545,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z6975 u88 88),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2828,Z4139⟩,⟨⟨Z988,Z5714,Z988,Z988⟩,⟨(R u39 Z1984 39),Z7362,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3037,Z4494⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5156,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1287 93),Z6270,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2321 109),(R (R Z7716 u28 28) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3433⟩,⟨⟨(R u72 Z380 72),Z5444,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1503 29),Z6658,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2605 113),Z3716⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z5592,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1826,(R Z7083 u88 88),Z1826,Z1826⟩,(R u56 Z2859 56),Z4274⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5778,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u72 Z2069 72),(R (R Z7513 u28 28) u92 92),(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z3066,Z4570⟩⟩,⟨⟨⟨(R u12 Z150 12),Z5322,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1353,Z6418,Z1353,Z1353⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z7777,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3488⟩,⟨⟨(R u12 Z460 12),Z5475,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z6820 u88 88),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,Z2670,Z3774⟩,⟨⟨Z900,Z5620,Z900,Z900⟩,⟨(R u98 Z1855 98),(R Z7151 u64 64),(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R Z2970 u42 42),Z4346⟩,⟨⟨Z1098,Z5978,Z1098,Z1098⟩,⟨(R u106 Z2178 106),(R (R Z7580 u28 28) u92 92),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126),Z5074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5109,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,Z6078,Z1148,Z1148⟩,⟨Z2237,(R (R Z7659 u64 64) u88 88),Z2237,Z2237⟩,(R u126 Z3294 126)⟩,⟨⟨Z264,Z5376,Z264,Z264⟩,⟨(R Z1408 u92 92),(R (R Z6510 u28 28) u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7822 u64 64),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3574⟩,⟨⟨(R u15 Z530 15),Z5523,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6865,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R u126 Z2769 126),Z3881⟩,⟨⟨Z960,Z5675,Z960,Z960⟩,⟨(R Z1949 u34 34),(R (R (R Z7332 u28 28) u88 88) u92 92),(R Z1949 u34 34),(R Z1949 u34 34)⟩,Z3006,Z4451⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5133,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1203,(R Z6166 u64 64),Z1203,Z1203⟩,⟨(R u106 Z2271 106),(R (R Z7697 u28 28) u92 92),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3337⟩,⟨⟨(R u72 Z289 72),Z5425,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1486 93),Z6606,(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2575,Z3644⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5553,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1799,Z7002,Z1799,Z1799⟩,(R (R Z2836 u103 103) u120 120),Z4151⟩,⟨⟨Z993,Z5722,Z993,Z993⟩,⟨(R (R u39 Z1999 39) u47 47),Z7375,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,Z3043,Z4510⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5164,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1304,Z6350,Z1304,Z1304⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R Z7720 u28 28) u92 92),(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩,Z3451⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5451,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1527 93),Z6694,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2615 113),Z3724⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5598,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1836,Z7099,Z1836,Z1836⟩,(R (R u56 Z2864 56) u64 64),Z4291⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z5802,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2083,(R (R Z7518 u28 28) u92 92),Z2083,Z2083⟩,Z3079,Z4599⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5331,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1357 u92 92),Z6434,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u80 Z2479 80),(R Z7786 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3498⟩,⟨⟨(R u12 Z473 12),Z5494,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1566 29),(R (R Z6828 u64 64) u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2677 u120 120),Z3823⟩,⟨⟨Z921,Z5640,Z921,Z921⟩,⟨(R u98 Z1859 98),(R (R Z7177 u28 28) u92 92),(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2976,Z4366⟩,⟨⟨Z1111,Z5998,Z1111,Z1111⟩,⟨Z2197,Z7606,Z2197,Z2197⟩,(R u126 (R (R Z3209 u110 110) u125 125) 126),Z5087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5115,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1160,Z6106,Z1160,Z1160⟩,⟨Z2241,(R Z7663 u88 88),Z2241,Z2241⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z269 u8 8),Z5385,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1412,(R (R Z6526 u28 28) u92 92),Z1412,Z1412⟩,⟨(R u49 Z2529 49),(R Z7836 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3591⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z5531,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6880 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2783 u120 120),Z3885⟩,⟨⟨Z969,Z5695,Z969,Z969⟩,⟨(R u98 Z1957 98),(R Z7339 u88 88),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3028,Z4466⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5139,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1212,Z6202,Z1212,Z1212⟩,⟨(R u106 Z2280 106),(R (R Z7706 u28 28) u92 92),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3352⟩,⟨⟨Z298,Z5432,Z298,Z298⟩,⟨(R u93 Z1491 93),Z6618,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2587 49),Z3656⟩,⟨⟨Z671,Z5572,Z671,Z671⟩,⟨(R (R Z1813 u97 97) u103 103),Z7016,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u56 Z2843 56),Z4179⟩,⟨⟨Z1001,Z5742,Z1001,Z1001⟩,⟨(R u39 Z2032 39),Z7386,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3047,Z4531⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5184,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1327,Z6374,Z1327,Z1327⟩,⟨(R u109 Z2409 109),(R (R (R Z7729 u28 28) u64 64) u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3456⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5458,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1532 93),Z6756,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u56 Z2633 56),Z3756⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5605,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 Z1845 98),(R Z7111 u88 88),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u113 Z2921 113),Z4314⟩,⟨⟨(R u93 Z1076 93),Z5810,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2121 109),Z7547,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3092,Z4675⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5339,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1376,(R (R (R Z6451 u28 28) u88 88) u92 92),Z1376,Z1376⟩,⟨(R u49 Z2490 49),Z7798,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3531⟩,⟨⟨Z502,Z5502,Z502,Z502⟩,⟨(R u93 Z1580 93),(R (R Z6833 u28 28) u92 92),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2705,Z3830⟩,⟨⟨Z926,Z5651,Z926,Z926⟩,⟨Z1869,(R (R Z7240 u28 28) u92 92),Z1869,Z1869⟩,(R u126 Z2983 126),Z4378⟩,⟨⟨Z1119,Z6018,Z1119,Z1119⟩,⟨Z2209,(R (R (R Z7635 u28 28) u88 88) u92 92),Z2209,Z2209⟩,(R (R Z3235 u47 47) u64 64),Z5091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5121,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1187,(R (R Z6126 u28 28) u92 92),Z1187,Z1187⟩,⟨(R u12 Z2251 12),(R Z7669 u88 88),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3317⟩,⟨⟨(R u72 Z277 72),Z5407,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1472 29),Z6571,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 (R u98 Z2551 98) 113),Z3614⟩,⟨⟨(R Z564 u79 79),Z5537,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z6952,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,(R u56 (R u39 Z2795 39) 56),Z4130⟩,⟨⟨Z980,Z5706,Z980,Z980⟩,⟨Z1966,(R (R Z7346 u28 28) u92 92),Z1966,Z1966⟩,Z3032,Z4474⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5147,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1254,(R Z6246 u88 88),Z1254,Z1254⟩,⟨(R u45 Z2306 45),(R (R (R Z7711 u28 28) u64 64) u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3372⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z5438,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6646,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2591 49),Z3677⟩,⟨⟨(R Z722 u110 110),Z5580,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1818,(R Z7056 u88 88),Z1818,Z1818⟩,(R u56 Z2850 56),Z4258⟩,⟨⟨Z1018,Z5755,Z1018,Z1018⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z7503 u88 88),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,Z3052,Z4551⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5314,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1331 u28 28),Z6390,(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7771,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3463⟩,⟨⟨(R u65 Z440 65),Z5464,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6794 u88 88),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z2652,Z3761⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5612,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1849,(R (R Z7125 u28 28) u92 92),Z1849,Z1849⟩,(R Z2942 u125 125),Z4330⟩,⟨⟨(R u93 Z1088 93),Z5861,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z7571 u88 88),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,(R u45 (R u29 Z3121 29) 45),Z4707⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5351,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1384 u28 28),(R Z6470 u88 88),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u113 Z2508 113),Z7803,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3542⟩,⟨⟨(R Z506 u76 76),Z5511,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1592 93),Z6849,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2719 113),Z3860⟩,⟨⟨Z931,Z5658,Z931,Z931⟩,⟨(R u109 Z1917 109),(R Z7264 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2987,Z4399⟩,⟨⟨Z1139,Z6038,Z1139,Z1139⟩,⟨Z2219,(R (R (R Z7639 u28 28) u88 88) u92 92),Z2219,Z2219⟩,Z3246,Z5097⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24326 ok24326)
