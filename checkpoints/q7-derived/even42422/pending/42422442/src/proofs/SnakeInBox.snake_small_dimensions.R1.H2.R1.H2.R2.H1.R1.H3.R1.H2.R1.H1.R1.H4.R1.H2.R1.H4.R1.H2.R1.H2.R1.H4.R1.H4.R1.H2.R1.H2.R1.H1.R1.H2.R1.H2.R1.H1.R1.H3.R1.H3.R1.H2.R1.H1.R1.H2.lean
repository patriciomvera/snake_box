import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s26025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620667285532) (lf 57349) (lf 57349)) (node (lf 88255274414894044026257412) (lf 8264952088618760306734) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 140753461534830) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577847527)) (node (node (lf 4899086345) (lf 15033720928) (lf 4899086345) (lf 4899086345)) (node (lf 26941055082509) (lf 954868679756595264) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 96768029491236) (lf 130306155323589) (lf 130306155323589)) (lf 2023543)) (node (node (lf 96216999387271) (lf 711654508266242076) (lf 96216999387271) (lf 96216999387271)) (node (lf 3691421747) (lf 140747891376140) (lf 3691421747) (lf 3691421747)) (lf 12618104422856248573974) (lf 3375385)) (node (node (lf 5838659591) (lf 810734799580200990) (lf 5838659591) (lf 5838659591)) (node (lf 4362543159) (lf 1071946881670430756) (lf 4362543159) (lf 4362543159)) (lf 193520556818524) (lf 3457357))) (node (node (node (lf 1597579) (lf 783720904101576748) (lf 1597579) (lf 1597579)) (node (lf 12282355879) (lf 963865983540903982) (lf 12282355879) (lf 12282355879)) (node (lf 118210990497927) (lf 17180983304) (lf 118210990497927) (lf 118210990497927)) (lf 1071986469458493610)) (node (node (lf 13624500363) (lf 6715326490739862650896) (lf 13624500363) (lf 13624500363)) (node (lf 1062946280693907620) (lf 123158993305676) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 61028197523471) (lf 107763951239216) (lf 61028197523471) (lf 61028197523471)) (lf 1693418338862825528)) (node (node (lf 1225005488064806924) (lf 7527055294175667142684) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 64325255864341) (lf 738675560972320788) (lf 64325255864341) (lf 64325255864341)) (lf 761939) (lf 3227941)) (node (node (lf 963870385950048390) (lf 918821190637289502) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516147) (lf 891809493645049904) (lf 516147) (lf 516147)) (lf 1925349) (lf 3440993))) (node (node (node (lf 10000343173) (lf 918841538044854318) (lf 10000343173) (lf 10000343173)) (node (lf 15637815463) (lf 8265006135112823734324) (lf 15637815463) (lf 15637815463)) (node (lf 128107132035271) (lf 81373390077966) (lf 128107132035271) (lf 128107132035271)) (lf 15906480301)) (node (node (lf 112709673787531) (lf 7379481334988652527632) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318524510351) (lf 698134917183275016) (lf 97318524510351) (lf 97318524510351)) (node (lf 7718232147) (lf 17181376568) (lf 7718232147) (lf 7718232147)) (lf 140753999085790)) (node (node (lf 14161191059) (lf 7527136358968959959068) (lf 14161191059) (lf 14161191059)) (node (lf 828761849185206420) (lf 882790749182656534) (lf 828761849185206420) (lf 828761849185206420)) (lf 999920077649821850) (lf 3211569)) (node (node (lf 1269907) (lf 8264925065921484406828) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 114362363895876) (lf 4362592311) (lf 4362592311)) (lf 7852597349) (lf 3285391))) (node (node (node (lf 4764852231) (lf 12885426211) (lf 4764852231) (lf 4764852231)) (node (lf 1044931881714614408) (lf 105565330604086) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5302214667) (lf 135249863294996) (lf 5302214667) (lf 5302214667)) (lf 16577880243)) (node (node (lf 7527046280383705464964) (lf 7527136352371890192400) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189365777) (lf 698136016963354636) (lf 26941189365777) (lf 26941189365777)) (node (lf 16443416787) (lf 130857453863016) (lf 16443416787) (lf 16443416787)) (lf 3482023)) (node (node (lf 99516339626117) (lf 123155772080156) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 1704059) (lf 101717107859607) (lf 101717107859607)) (lf 1810589) (lf 3473729)) (node (node (lf 10551960982613777399822) (lf 8265006130714777223212) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17181450424) (lf 140750776918086) (lf 17181450424) (lf 17181450424)) (lf 16443547813) (lf 878297594512916496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774708756708950046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 7822239238048180518958) (lf 12148056197) (lf 12148056197)) (node (lf 112713432342661) (lf 76974940848136) (lf 112713432342661) (lf 112713432342661)) (lf 16577781927)) (node (node (lf 13490004103) (lf 6346382602065745772560) (lf 13490004103) (lf 13490004103)) (node (lf 90671650296583557193433100) (lf 8265096213702441074752) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960629957) (lf 130852890460196) (lf 130306960629957) (lf 130306960629957)) (lf 7986667575)) (node (node (lf 6420178585566483398790) (lf 86871887822876) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308936883) (lf 738675560569667598) (lf 16308936883) (lf 16308936883)) (lf 14967038103) (lf 3375389)) (node (node (lf 47832446984211) (lf 98966650126366) (lf 47832446984211) (lf 47832446984211)) (node (lf 466997) (lf 882796796832153638) (lf 466997) (lf 466997)) (lf 17248821471) (lf 3391829))) (node (node (node (lf 1089541) (lf 900814494413422636) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 116559910174766) (lf 15503646887) (lf 15503646887)) (node (lf 8486466154191170060422) (lf 90169349013516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1639370194860933196)) (node (node (lf 42333143932939) (lf 7822131135164449013776) (lf 42333143932939) (lf 42333143932939)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 130853695766576) (lf 123709085556937) (lf 123709085556937)) (lf 1007723)) (node (node (lf 114908697059465) (lf 6715425576528734748700) (lf 114908697059465) (lf 114908697059465)) (node (lf 93091568025198314593337364) (lf 882790749048438804) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 778267) (lf 3162407)) (node (node (lf 3825393685) (lf 112160789856286) (lf 3825393685) (lf 3825393685)) (node (lf 417835) (lf 1071953478740197424) (lf 417835) (lf 417835)) (lf 1925351) (lf 3539297))) (node (node (node (lf 11074117765) (lf 878307492533633076) (lf 11074117765) (lf 11074117765)) (node (lf 12416589989) (lf 7896125296833490157620) (lf 12416589989) (lf 12416589989)) (node (lf 14027399365) (lf 107761669537806) (lf 14027399365) (lf 14027399365)) (lf 61029808201775)) (node (node (lf 86321394720901) (lf 95667175669776) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403519221903) (lf 738675560167014408) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916691) (lf 17181474884) (lf 14295916691) (lf 14295916691)) (lf 16510730462)) (node (node (lf 1220629) (lf 8265006121918684200988) (lf 1220629) (lf 1220629)) (node (lf 1098979476296204436) (lf 1071941933532561430) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6510321693) (lf 3522869)) (node (node (lf 10478164980977407000588) (lf 810742496161595436) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228309023) (lf 1098986071620747332) (lf 4228309023) (lf 4228309023)) (lf 7315693605) (lf 3252619))) (node (node (node (lf 9597689991) (lf 918844288233209928) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 954863182198456374) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 96767089967126) (lf 1679437) (lf 1679437)) (lf 7852679221)) (node (node (lf 1171471) (lf 109960827043856) (lf 1171471) (lf 1171471)) (node (lf 11879702701) (lf 738675560435449868) (lf 11879702701) (lf 11879702701)) (node (lf 14832803989) (lf 17181802604) (lf 14832803989) (lf 14832803989)) (lf 3178761)) (node (node (lf 810733704834072708) (lf 774706002561171486) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968418967) (lf 16375832692) (lf 135801968418967) (lf 135801968418967)) (lf 6510338079) (lf 3178821)) (node (node (lf 999886538786652302) (lf 7896125292435443646508) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 17181573275) (lf 581699) (lf 581699)) (lf 7986815079) (lf 918841536031588368)))) (node (node (node (node (lf 1335429) (lf 918823944785068062) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 864786791201767470) (lf 125905692565637) (lf 125905692565637)) (node (lf 7822338331541218279556) (lf 7305586267904576503816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638257865)) (node (node (lf 13490069641) (lf 7084252365015470014480) (lf 13490069641) (lf 13490069641)) (node (lf 90673421238059478307602444) (lf 123158187999296) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707800064226900869260) (lf 101166210285606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577781975)) (node (node (lf 783713206245908614) (lf 7527046286976412385308) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1482805) (lf 891797947900542990) (lf 1482805) (lf 1482805)) (lf 9076798001593970114710) (lf 3490077)) (node (node (lf 118209782145171) (lf 8264961087021922041886) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 1062940781927301158) (lf 12953526455) (lf 12953526455)) (lf 1153045214564942032) (lf 3359067))) (node (node (node (lf 4630585349) (lf 94568939372588) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298439) (lf 7527091336166825705524) (lf 127005875298439) (lf 127005875298439)) (node (lf 40136939708425) (lf 13959790604) (lf 40136939708425) (lf 40136939708425)) (lf 13429720636300764741676)) (node (node (lf 42334217707533) (lf 7084324422609508073488) (lf 42334217707533) (lf 42334217707533)) (node (lf 25841409253391) (lf 90170356359204) (lf 25841409253391) (lf 25841409253391)) (node (lf 123159329734856) (lf 107764488110136) (lf 123159329734856) (lf 123159329734856)) (lf 17181868268)) (node (node (lf 114910844559497) (lf 8264952078723155656732) (lf 114910844559497) (lf 114910844559497)) (node (lf 134702591025331) (lf 1062934734143586324) (lf 134702591025331) (lf 134702591025331)) (lf 1810635) (lf 3326247)) (node (node (lf 153935386165268) (lf 10603839518) (lf 153935386165268) (lf 153935386165268)) (node (lf 1400987) (lf 114361557778459) (lf 1400987) (lf 1400987)) (lf 1990891) (lf 3178857))) (node (node (node (lf 13221798021) (lf 12215148598) (lf 13221798021) (lf 13221798021)) (node (lf 15637880997) (lf 12080234548) (lf 15637880997) (lf 15637880997)) (node (lf 13490495625) (lf 130851414065166) (lf 13490495625) (lf 13490495625)) (lf 16040911023)) (node (node (lf 112710479126669) (lf 810727102998806544) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403384938639) (lf 882790748243132424) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 135253218738246) (lf 1744981) (lf 1744981)) (lf 3162371)) (node (node (lf 3557007381) (lf 8265060165114212745244) (lf 3557007381) (lf 3557007381)) (node (lf 65424767508519) (lf 11812429872) (lf 65424767508519) (lf 65424767508519)) (lf 15101305037) (lf 3391803)) (node (node (lf 86321998758028) (lf 7527091331768779194412) (lf 86321998758028) (lf 86321998758028)) (node (lf 11806208975238779568176) (lf 140750642700356) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15906709733) (lf 3187075))) (node (node (node (lf 10134610055) (lf 116553870327875) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 8265105215404137693238) (lf 15772000427) (lf 15772000427)) (node (lf 12249052438445024641036) (lf 13959872534) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 13724904574675183108148)) (node (node (lf 43432789794827) (lf 116557896908816) (lf 43432789794827) (lf 43432789794827)) (node (lf 11879702673) (lf 882790748511567884) (lf 11879702673) (lf 11879702673)) (node (lf 134704470204565) (lf 17181884534) (lf 134704470204565) (lf 134704470204565)) (lf 3293449)) (node (node (lf 954862087519248516) (lf 783713201815928862) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1107986675685277846) (lf 2097307) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1843423) (lf 3293509)) (node (node (lf 1368227) (lf 11543363628) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 1108013062084804712) (lf 1630403) (lf 1630403)) (lf 7449927751) (lf 13087408144)))) (node (node (node (node (lf 1335431) (lf 963877533244899358) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 109962840309806) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 108860778528776) (lf 1630279) (lf 1630279)) (lf 15906726091)) (node (node (lf 11476770955) (lf 85771570872336) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 13690847308) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197556295) (lf 130853024677926) (lf 61028197556295) (lf 61028197556295)) (lf 7986913385)) (node (node (lf 26939175854093) (lf 94568469331996) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412517) (lf 1071941932995690510) (lf 64324987412517) (lf 64324987412517)) (lf 14363033800) (lf 3473695)) (node (node (lf 118209782145159) (lf 7822284265248361283614) (lf 118209782145159) (lf 118209782145159)) (node (lf 499763) (lf 140748629696550) (lf 499763) (lf 499763)) (lf 876647) (lf 3490139))) (node (node (node (lf 2483200005) (lf 1008913530458210348) (lf 2483200005) (lf 2483200005)) (node (lf 11208532105) (lf 100067638165556) (lf 11208532105) (lf 11208532105)) (node (lf 13490512069) (lf 936838891842076684) (lf 13490512069) (lf 13490512069)) (lf 130307900154029)) (node (node (lf 80999653353768227677749252) (lf 94567664025616) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91276186993368266130636814) (lf 13959913595) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1008921229187940496) (lf 129754720993336) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17249001711)) (node (node (lf 936845489248239752) (lf 819740899323330588) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101716973625493) (lf 10403102742) (lf 101716973625493) (lf 101716973625493)) (lf 1826971) (lf 3457325)) (node (node (lf 237595) (lf 117658348077086) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 1071957876786708536) (lf 4362575901) (lf 4362575901)) (lf 1990819) (lf 3195245))) (node (node (node (lf 2617319431) (lf 954870336271843392) (lf 2617319431) (lf 2617319431)) (node (lf 15637815433) (lf 7527136373262611120182) (lf 15637815433) (lf 15637815433)) (node (lf 128107132035209) (lf 90169885884436) (lf 128107132035209) (lf 128107132035209)) (lf 111830139851395719213236274)) (node (node (lf 112711552835717) (lf 7527091316375616405520) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071953480082833550) (lf 1062934733338279944) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12544308438262509879316) (lf 15973613678) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3293443)) (node (node (lf 46732801187861) (lf 10469621788) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 13154607172) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1810645) (lf 3350935)) (node (node (lf 1302559) (lf 7527136367765052981292) (lf 1302559) (lf 1302559)) (node (lf 1441187618913452080) (lf 1071965573368102982) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 16443613413) (lf 878287698908119056))) (node (node (node (lf 13355901063) (lf 14227767363) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 7822338327135587500096) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 135249997512726) (lf 114912724082829) (lf 114912724082829)) (lf 16443547861)) (node (node (lf 81605370723237347941498886) (lf 6641539521041959993372) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 106114751766673) (lf 1062934733606715404) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 140751448604740) (lf 52232641372183) (lf 52232641372183)) (lf 3162383)) (node (node (lf 5838659603) (lf 95668115193886) (lf 5838659603) (lf 5838659603)) (node (lf 35737953558581) (lf 882795697320525860) (lf 35737953558581) (lf 35737953558581)) (lf 1843297) (lf 3227975)) (node (node (lf 10773132750418740527108) (lf 6715425586424339398702) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734412161093) (lf 1108015261108060268) (lf 46734412161093) (lf 46734412161093)) (lf 16040927463) (lf 878297595318222876))))) (node (node (node (node (node (lf 90117) (lf 10940022812) (lf 90117) (lf 90117)) (node (lf 12148121765) (lf 98967723868206) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115941660810297348) (lf 1108019659154571380) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040911047)) (node (node (lf 9740205138888510980100) (lf 15033172035) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926672416805) (lf 963875879145553984) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724033677) (lf 101166076067876) (lf 114912724033677) (lf 114912724033677)) (lf 7986896983)) (node (node (lf 96217938927759) (lf 7822131141761518780444) (lf 96217938927759) (lf 96217938927759)) (node (lf 7717953587) (lf 698139315632504846) (lf 7717953587) (lf 7717953587)) (lf 14430134471) (lf 3408153)) (node (node (lf 5838921751) (lf 7822230222052832739358) (lf 5838921751) (lf 5838921751)) (node (lf 466999) (lf 1098968479434702884) (lf 466999) (lf 466999)) (lf 23623114846) (lf 3359055))) (node (node (node (lf 1335443) (lf 878297596391964716) (lf 1335443) (lf 1335443)) (node (lf 11745419399) (lf 1008901980485697582) (lf 11745419399) (lf 11745419399)) (node (lf 1035945575462789314) (lf 7305658325498614562824) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1941613)) (node (node (lf 7453250302387237781643) (lf 7084261372214724771856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280693907596) (lf 14227767374) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12322920488879339946054) (lf 108863462883376) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 206716105719864)) (node (node (lf 1225005488064790536) (lf 7895990175650529263644) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 64324987297813) (lf 747682760227078164) (lf 64324987297813) (lf 64324987297813)) (lf 1007709) (lf 3260709)) (node (node (lf 963870386419851398) (lf 7822338308443889827870) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516139) (lf 114361021718576) (lf 516139) (lf 516139)) (lf 1990885) (lf 3473761))) (node (node (node (lf 11074084997) (lf 107214061289518) (lf 11074084997) (lf 11074084997)) (node (lf 12416508041) (lf 105565196386356) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614601) (lf 82472901722126) (lf 114912455614601) (lf 114912455614601)) (lf 1067481769849749676)) (node (node (lf 95118293049483) (lf 7527055287578597376016) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403519221931) (lf 698136016694919176) (lf 131403519221931) (lf 131403519221931)) (node (lf 5839151123) (lf 108864805060676) (lf 5839151123) (lf 5839151123)) (lf 17181884654)) (node (node (lf 12013723795) (lf 864776895597117468) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319140) (lf 891797948437413910) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1810525) (lf 3244337)) (node (node (lf 1269899) (lf 95669054717996) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 1044942876092203076) (lf 4362592303) (lf 4362592303)) (lf 7047258181) (lf 3482023))) (node (node (node (lf 2617434119) (lf 12886237248) (lf 2617434119) (lf 2617434119)) (node (lf 1044936279761125512) (lf 7896125297933001785398) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772262603) (lf 140751448211476) (lf 15772262603) (lf 15772262603)) (lf 1108019665060905138)) (node (node (lf 7527046286980976582794) (lf 864770298527350800) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416622097) (lf 698139315498287116) (lf 35737416622097) (lf 35737416622097)) (node (lf 14295916693) (lf 135255500439656) (lf 14295916693) (lf 14295916693)) (lf 3514795)) (node (node (lf 117108525670533) (lf 6420241643651337650206) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 15570526312) (lf 135802102669479) (lf 135802102669479)) (lf 1826911) (lf 3506497)) (node (node (lf 87421510402190) (lf 105564659515436) (lf 87421510402190) (lf 87421510402190)) (node (lf 17181450416) (lf 127557308735592) (lf 17181450416) (lf 17181450416)) (lf 15369543845) (lf 878307490117713936)))) (node (node (node (node (lf 1106053) (lf 878296495940796446) (lf 1106053) (lf 1106053)) (node (lf 15369412773) (lf 8264961095818015064110) (lf 15369412773) (lf 15369412773)) (node (lf 117111478853765) (lf 78074452492296) (lf 117111478853765) (lf 117111478853765)) (lf 15503777959)) (node (node (lf 9731907717) (lf 6420169578360718196752) (lf 9731907717) (lf 9731907717)) (node (lf 90673421238059478307651620) (lf 116561118134336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 135250937036836) (lf 130305886822541) (lf 130305886822541)) (lf 13798700558169410289718)) (node (node (lf 711647915559436422) (lf 6420241642551826022428) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12282388627) (lf 747682759824424974) (lf 12282388627) (lf 12282388627)) (lf 16577650887) (lf 3391773)) (node (node (lf 47832447049751) (lf 7084369466302363254814) (lf 47832447049751) (lf 47832447049751)) (node (lf 532537) (lf 891803996086911014) (lf 532537) (lf 532537)) (lf 15101305041) (lf 3539285))) (node (node (node (lf 872488965) (lf 900827139401121836) (lf 872488965) (lf 872488965)) (node (lf 15503515783) (lf 117659421818926) (lf 15503515783) (lf 15503515783)) (node (lf 1035945575395639430) (lf 91268860657676) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1639370194860933164)) (node (node (lf 15944059559941) (lf 86871082516496) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941189316623) (lf 123159664394326) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724066449) (lf 134152230699056) (lf 114912724066449) (lf 114912724066449)) (lf 17248985325)) (node (node (lf 114910844559503) (lf 7527082315773431414812) (lf 114910844559503) (lf 114910844559503)) (node (lf 93091568025198314593222676) (lf 891797948303196180) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 104576584825608356753915930) (lf 3211559)) (node (node (lf 3825393673) (lf 954849988058923038) (lf 3825393673) (lf 3825393673)) (node (lf 94905178124558540946620442) (lf 1098975076504469552) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1990887) (lf 3162467))) (node (node (node (lf 13221601413) (lf 1008913530995081268) (lf 13221601413) (lf 13221601413)) (node (lf 11879620745) (lf 112162266251316) (lf 11879620745) (lf 11879620745)) (node (lf 128107132035269) (lf 108861181181966) (lf 128107132035269) (lf 128107132035269)) (lf 1648378493627318318)) (node (node (lf 95117487743109) (lf 6715425569931664982032) (lf 95117487743109) (lf 95117487743109)) (node (lf 96218744414351) (lf 747682759421771784) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309215443) (lf 13960265798) (lf 16309215443) (lf 16309215443)) (lf 2105569)) (node (node (lf 1946329107) (lf 105563585773596) (lf 1946329107) (lf 1946329107)) (node (lf 1499191) (lf 11007123492) (lf 1499191) (lf 1499191)) (lf 6241820749) (lf 3359031)) (node (node (lf 10478164998020038606868) (lf 7822230229749414133804) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 1107993270875504708) (lf 4228243487) (lf 4228243487)) (lf 7852564549) (lf 3309943))) (node (node (node (lf 10134560903) (lf 13423370312) (lf 10134560903) (lf 10134560903)) (node (lf 3154485291) (lf 1008906378532208694) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 101165136543766) (lf 42336231399437) (lf 42336231399437)) (lf 64329148440629)) (node (node (lf 25840603766799) (lf 918813494055895056) (lf 25840603766799) (lf 25840603766799)) (node (lf 106114751783085) (lf 747682759690207244) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443416773) (lf 135255903092846) (lf 16443416773) (lf 16443416773)) (lf 3211529)) (node (node (lf 954848892909928580) (lf 8264916051025648255006) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968320663) (lf 16509747227) (lf 135801968320663) (lf 135801968320663)) (lf 6376054863) (lf 3195205)) (node (node (lf 303139) (lf 8265060173910305767468) (lf 303139) (lf 303139)) (node (lf 614467) (lf 1062977065811017832) (lf 614467) (lf 614467)) (lf 7047274567) (lf 963877532305375248)))) (node (node (node (node (lf 1597573) (lf 918841536971112478) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 7822284274044454305838) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 91268592222216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 128108541542600)) (node (node (lf 900799099506311300) (lf 7526974222785304559632) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292621) (lf 123158724870216) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 107763280150566) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577781943)) (node (node (lf 783713206178758790) (lf 774704903049543708) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638579237) (lf 114359612325902) (lf 31339638579237) (lf 31339638579237)) (lf 14430150857) (lf 3359007)) (node (node (lf 100615985488007) (lf 100066161770526) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526453) (lf 1071947981182058534) (lf 12953526453) (lf 12953526453)) (lf 843877) (lf 3391835))) (node (node (node (lf 1409392645) (lf 107213927071788) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 7822239241346715402292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 127552744914956) (lf 57729259986953) (lf 57729259986953)) (lf 1639370194458083372)) (node (node (lf 24740957888517) (lf 7379472327789397770256) (lf 24740957888517) (lf 24740957888517)) (node (lf 61026049810471) (lf 91269867986982) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912656949392) (lf 108863999754296) (lf 114912656949392) (lf 114912656949392)) (lf 17181868252)) (node (node (lf 792713258540826760) (lf 98966515908636) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 99517816152213) (lf 1071941933398343700) (lf 99517816152213) (lf 99517816152213)) (lf 1810587) (lf 3375405)) (node (node (lf 153935386165256) (lf 8265096195010743402526) (lf 153935386165256) (lf 153935386165256)) (node (lf 11946770586) (lf 114361558589496) (lf 11946770586) (lf 11946770586)) (lf 1925315) (lf 3211625))) (node (node (node (lf 1105927) (lf 900827140743299136) (lf 1105927) (lf 1105927)) (node (lf 15637717129) (lf 116560312827956) (lf 15637717129) (lf 15637717129)) (node (lf 128106595131529) (lf 135249460641806) (lf 128106595131529) (lf 128106595131529)) (lf 131407344877742)) (node (node (lf 112711552868493) (lf 7822230214356251344912) (lf 112711552868493) (lf 112711552868493)) (node (lf 792729753094504590) (lf 891797947497889800) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 64327135158341) (lf 17181491270) (lf 64327135158341) (lf 64327135158341)) (lf 3187075)) (node (node (lf 5704491029) (lf 112160655638556) (lf 5704491029) (lf 5704491029)) (node (lf 30239992635415) (lf 11812167728) (lf 30239992635415) (lf 30239992635415)) (lf 1843421) (lf 3473723)) (node (node (lf 120956816408724) (lf 819749695416352812) (lf 120956816408724) (lf 120956816408724)) (node (lf 1441187619047702584) (lf 114362498113606) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443580645) (lf 3219847))) (node (node (node (lf 11208351879) (lf 1335374) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 123157516910646) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601153036) (lf 127553416003606) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16443662549)) (node (node (lf 43432789794823) (lf 117657408552976) (lf 43432789794823) (lf 43432789794823)) (node (lf 106114751783057) (lf 891797947766325260) (lf 106114751783057) (lf 106114751783057)) (node (lf 9003002017000365523092) (lf 6789194543922755797030) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326217)) (node (node (lf 1237015) (lf 7822203200455068467230) (lf 1237015) (lf 1237015)) (node (lf 1107986675685179542) (lf 747687708499165220) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1827031) (lf 3342661)) (node (node (lf 1400995) (lf 116559775957036) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 140753058881640) (lf 1663171) (lf 1663171)) (lf 7449927719) (lf 734173611149213724)))) (node (node (node (node (lf 1597575) (lf 10940039198) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 918829986730311726) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 13959757832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906726059)) (node (node (lf 13624254603) (lf 6346391609265000529936) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 8265096220299510841420) (lf 130304007577741) (lf 130304007577741)) (node (lf 43435743043599) (lf 135251071254566) (lf 43435743043599) (lf 43435743043599)) (lf 7986815033)) (node (node (lf 26939175854089) (lf 6641611578635998052380) (lf 26939175854089) (lf 26939175854089)) (node (lf 33538930286629) (lf 1107970730014720014) (lf 33538930286629) (lf 33538930286629)) (lf 15034138824) (lf 3522847)) (node (node (lf 819742003734659206) (lf 7896071241543333707806) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499755) (lf 828759092217905179) (lf 499755) (lf 499755)) (lf 843843) (lf 3318163))) (node (node (node (lf 4630683653) (lf 11544059948) (lf 4630683653) (lf 4630683653)) (node (lf 15637733541) (lf 7527136372163099492404) (lf 15637733541) (lf 15637733541)) (node (lf 128106595147973) (lf 6494001588452941152268) (lf 128106595147973) (lf 128106595147973)) (lf 15906676941)) (node (node (lf 81000834017446539126980612) (lf 6641611572038928285712) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 129752774959212) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 130854232637496) (lf 1728595) (lf 1728595)) (lf 17249001695)) (node (node (lf 1543675923) (lf 7896026204447548293148) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 738675561106538518) (lf 134702591025317) (lf 134702591025317)) (lf 1728715) (lf 3359023)) (node (node (lf 253979) (lf 123155906297886) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 1107986673805738040) (lf 4094074925) (lf 4094074925)) (lf 8929278100447367282850) (lf 3244397))) (node (node (node (lf 4764803079) (lf 963877535526600768) (lf 4764803079) (lf 4764803079)) (node (lf 15637880969) (lf 864791189248278582) (lf 15637880969) (lf 15637880969)) (node (lf 15638012041) (lf 96766955749396) (lf 15638012041) (lf 15638012041)) (lf 16577896691)) (node (node (lf 112711552966797) (lf 819734302253563920) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071952929991475342) (lf 1071941932593037320) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308434414017740820) (lf 16376266868) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3326211)) (node (node (lf 99516339626131) (lf 8265096193911231774748) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 13288824902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14832803997) (lf 3375425)) (node (node (lf 10551816850382935736334) (lf 864785691690139692) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 141300197695665) (lf 1098987171132375110) (lf 141300197695665) (lf 141300197695665)) (lf 15906676933) (lf 878288798419763216))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131685) (lf 7896125303430559924288) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 17181098006) (lf 130305886871749) (lf 130305886871749)) (lf 16443547829)) (node (node (lf 87420906365067) (lf 6715326497336932417564) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953460881) (lf 1071941932861472780) (lf 12953460881) (lf 12953460881)) (lf 65426780905495) (lf 3244303)) (node (node (lf 2080563207) (lf 6715425577628246376478) (lf 2080563207) (lf 2080563207)) (node (lf 3825655861) (lf 891802896575283236) (lf 3825655861) (lf 3825655861)) (lf 193520556818524) (lf 3293511)) (node (node (lf 10773348927599370608674) (lf 7527082325669036064814) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 55531042086981) (lf 140753327317100) (lf 55531042086981) (lf 55531042086981)) (lf 16577798375) (lf 819740897712562204))))) (node (node (node (node (node (lf 90119) (lf 10469531676) (lf 90119) (lf 90119)) (node (lf 11611185285) (lf 7527091332868290822190) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115943859833552900) (lf 140753864188020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040911015)) (node (node (lf 9731907719) (lf 15033983072) (lf 9731907719) (lf 9731907719)) (node (lf 59926672416781) (lf 1008911876090347584) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301325) (lf 108862657576996) (lf 121510062301325) (lf 121510062301325)) (lf 7986896951)) (node (node (lf 96217938911371) (lf 7895918118056491204636) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282405043) (lf 698140415144149006) (lf 12282405043) (lf 12282405043)) (lf 14430134423) (lf 3424537)) (node (node (lf 30238650327059) (lf 7896017198347805163550) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362543157) (lf 1107975678689460260) (lf 4362543157) (lf 4362543157)) (lf 23623114844) (lf 3408207))) (node (node (node (lf 1597587) (lf 810742495423397932) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 11677581358) (lf 15503581351) (lf 15503581351)) (node (lf 963880284776317062) (lf 81373255860236) (lf 963880284776317062) (lf 963880284776317062)) (lf 59930564993069)) (node (node (lf 1155085) (lf 7526983229984559317008) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 14362001486) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322848423038629232654) (lf 13960085552) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 206715971502136)) (node (node (lf 79724190736521) (lf 8264925057125391384604) (lf 79724190736521) (lf 79724190736521)) (node (lf 93089501971846011145191444) (lf 792718756500865044) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 778323) (lf 3309861)) (node (node (lf 7896026205551422750854) (lf 7896125284738862252062) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516123) (lf 1044931880975925296) (lf 516123) (lf 516123)) (lf 1876163) (lf 3490145))) (node (node (node (lf 13221568645) (lf 11678277678) (lf 13221568645) (lf 13221568645)) (node (lf 15637880999) (lf 918833285265195060) (lf 15637880999) (lf 15637880999)) (node (lf 15638012103) (lf 96766553096206) (lf 15638012103) (lf 15638012103)) (lf 1957999)) (node (node (lf 112710479093899) (lf 783705505234534416) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318524477583) (lf 698139315229851656) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 13960249412) (lf 14430150867) (lf 14430150867)) (lf 17181884638)) (node (node (lf 14161207443) (lf 7822284264148849655836) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319124) (lf 114359612391446) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 6510321749) (lf 3391797)) (node (node (lf 1286173) (lf 7084360466799689891884) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 1062957274601717828) (lf 4362592287) (lf 4362592287)) (lf 7047258149) (lf 3539315))) (node (node (node (lf 4764917767) (lf 12885450816) (lf 4764917767) (lf 4764917767)) (node (lf 1044936280432230536) (lf 8265060179407863906358) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13758980235) (lf 90170020102166) (lf 13758980235) (lf 13758980235)) (lf 2007157)) (node (node (lf 7527046286980775231620) (lf 7822284257551779889168) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416605713) (lf 698140415009931276) (lf 35737416605713) (lf 35737416605713)) (node (lf 14832804037) (lf 17181769832) (lf 14832804037) (lf 14832804037)) (lf 3547567)) (node (node (lf 117110136348821) (lf 7084324430306089467934) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669463) (lf 15838961772) (lf 135802102669463) (lf 135802102669463)) (lf 6510338135) (lf 3522881)) (node (node (lf 122056462254230) (lf 109962706092076) (lf 122056462254230) (lf 122056462254230)) (node (lf 140750441873584) (lf 129756331991148) (lf 140750441873584) (lf 140750441873584)) (lf 1892455) (lf 900809545336029200)))) (node (node (node (node (lf 1138821) (lf 878301993499017246) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 100067235512366) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 82472499068936) (lf 117111747289221) (lf 117111747289221)) (lf 1908841)) (node (node (lf 110510650499205) (lf 6641530507245635469328) (lf 110510650499205) (lf 110510650499205)) (node (lf 90673421184014633310388236) (lf 8265105220901695832128) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898132676) (lf 17181212708) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577880279)) (node (node (lf 783705509597364358) (lf 6715389547731715719196) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16308953267) (lf 792718756098211854) (lf 16308953267) (lf 16308953267)) (lf 14430036119) (lf 3440925)) (node (node (lf 100615985488019) (lf 7527091324072197799966) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 114360350629926) (lf 106115288719541) (lf 106115288719541)) (lf 17248821469) (lf 3359063))) (node (node (node (lf 1409359877) (lf 918828892922937388) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 123156980039726) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 96766418878476) (lf 1646665) (lf 1646665)) (lf 13429720636300764741676)) (node (node (lf 24740957921293) (lf 6420241635954756255760) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026184060967) (lf 85221547401228) (lf 61026184060967) (lf 61026184060967)) (node (lf 123709085556881) (lf 135251742343216) (lf 123709085556881) (lf 123709085556881)) (lf 17248985309)) (node (node (lf 114908697043081) (lf 810733700068573212) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716973740197) (lf 114359612375060) (lf 101716973740197) (lf 101716973740197)) (lf 1827037) (lf 3227943)) (node (node (lf 3825377289) (lf 963857187447881758) (lf 3825377289) (lf 3825377289)) (node (lf 1466539) (lf 882806692436803640) (lf 1466539) (lf 1466539)) (lf 1892547) (lf 3309923))) (node (node (node (lf 11074183301) (lf 878307492667850806) (lf 11074183301) (lf 11074183301)) (node (lf 15637815461) (lf 954862082686828596) (lf 15637815461) (lf 15637815461)) (node (lf 114912455598217) (lf 13959806990) (lf 114912455598217) (lf 114912455598217)) (lf 13503516619794991923246)) (node (node (lf 112709673787525) (lf 7084360451406527102992) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384971431) (lf 792718755695558664) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134419) (lf 127556637229126) (lf 14430134419) (lf 14430134419)) (lf 2105537)) (node (node (lf 3556941843) (lf 7822338307344378200092) (lf 3556941843) (lf 3556941843)) (node (lf 34638441930791) (lf 11141341222) (lf 34638441930791) (lf 34638441930791)) (lf 6241820701) (lf 3424567)) (node (node (lf 10478164998020038606860) (lf 98967589650476) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581121) (lf 140750642249755) (lf 1581121) (lf 1581121)) (lf 7852564517) (lf 3424633))) (node (node (node (lf 11208302727) (lf 954875284275494988) (lf 11208302727) (lf 11208302727)) (node (lf 11745468587) (lf 12214452278) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 107762206408726) (lf 59928551661581) (lf 59928551661581)) (lf 7852564533)) (node (node (lf 43432789811215) (lf 112159850332176) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318524526737) (lf 792718755963994124) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295802005) (lf 17181818990) (lf 14295802005) (lf 14295802005)) (lf 3227913)) (node (node (lf 954862087519248530) (lf 94568603549726) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 828762948696850582) (lf 16510050422) (lf 828762948696850582) (lf 828762948696850582)) (lf 6376054815) (lf 3227973)) (node (node (lf 319523) (lf 112161729380396) (lf 319523) (lf 319523)) (node (lf 680003) (lf 1071984265065775208) (lf 680003) (lf 680003)) (lf 7047274535) (lf 9663963152)))) (node (node (node (node (lf 1138823) (lf 86866653634590) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 8265006131814288850990) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 96766150443016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449976939)) (node (node (lf 1006739467) (lf 702640711941718032) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577771) (lf 954875276826361932) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 13960003622) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577650871)) (node (node (lf 1187857) (lf 7895981168451274506268) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 1044920335231418382) (lf 31339638579221) (lf 31339638579221)) (lf 123159665344712) (lf 3408159)) (node (node (lf 118208171532423) (lf 7527136360068471586846) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565532897460) (lf 1098969578946330662) (lf 105565532897460) (lf 105565532897460)) (lf 876645) (lf 3440987))) (node (node (node (lf 2483134469) (lf 954870334929666092) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 7896026217641687826484) (lf 11879637157) (lf 11879637157)) (node (lf 57729259970569) (lf 135249326424076) (lf 57729259970569) (lf 57729259970569)) (lf 15906726093)) (node (node (lf 42333143932933) (lf 7527046280379342618640) (lf 42333143932933) (lf 42333143932933)) (node (lf 34637770711055) (lf 96767426125872) (lf 34637770711055) (lf 34637770711055)) (node (lf 123159329734800) (lf 13960151096) (lf 123159329734800) (lf 123159329734800)) (lf 17181802716)) (node (node (lf 7674638247921714299016) (lf 7084369465202851627036) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702322573477) (lf 140747420688404) (lf 134702322573477) (lf 134702322573477)) (lf 1827027) (lf 3391789)) (node (node (lf 153935386148872) (lf 116558836432926) (lf 153935386148872) (lf 153935386148872)) (node (lf 4362575925) (lf 114361558327352) (lf 4362575925) (lf 4362575925)) (lf 1925283) (lf 3309929))) (node (node (node (lf 1006706695) (lf 918841539252813888) (lf 1006706695) (lf 1006706695)) (node (lf 12416589961) (lf 117659824472116) (lf 12416589961) (lf 12416589961)) (node (lf 15638077641) (lf 17181032462) (lf 15638077641) (lf 15638077641)) (lf 1990771)) (node (node (lf 95118293049477) (lf 98965710602256) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071953480082866342) (lf 114359612276744) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 64327135043605) (lf 15570960488) (lf 64327135043605) (lf 64327135043605)) (lf 3195139)) (node (node (lf 3556941829) (lf 963856087936253980) (lf 3556941829) (lf 3556941829)) (node (lf 65424633159703) (lf 12349300792) (lf 65424633159703) (lf 65424633159703)) (lf 15101304989) (lf 3506491)) (node (node (lf 120956816408716) (lf 8264961094718503436332) (lf 120956816408716) (lf 120956816408716)) (node (lf 1441187619047702576) (lf 1044943975603830854) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15638241477) (lf 3416479))) (node (node (node (lf 13355835527) (lf 639043) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 109964048269376) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 130851950936086) (lf 114912724082885) (lf 114912724082885)) (lf 16443662517)) (node (node (lf 43433863667727) (lf 123154966773776) (lf 43433863667727) (lf 43433863667727)) (node (lf 12953460909) (lf 114359612309516) (lf 12953460909) (lf 12953460909)) (node (lf 1761367) (lf 1062963873617641528) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 2080563219) (lf 7895990176750040891422) (lf 2080563219) (lf 2080563219)) (node (lf 1107986125593821334) (lf 792723704772952100) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 14967038111) (lf 3162439)) (node (node (lf 1466531) (lf 117659287601196) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 1071986464089030764) (lf 1728707) (lf 1728707)) (lf 7986798663) (lf 878288799225069596)))) (node (node (node (node (lf 1204363) (lf 10603749406) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 8265060175009817395246) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 130851011411976) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040943819)) (node (node (lf 11476787339) (lf 6420178585559972954128) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 116561923440716) (lf 130303739076749) (lf 130303739076749)) (node (lf 61029271330887) (lf 17181229094) (lf 61029271330887) (lf 61029271330887)) (lf 7852597305)) (node (node (lf 26939175837705) (lf 6715398554930970476572) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638464533) (lf 698140415546802196) (lf 31339638464533) (lf 31339638464533)) (lf 15034122440) (lf 3178789)) (node (node (lf 963857191810515078) (lf 8265006123018195828766) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499739) (lf 828759096714264624) (lf 499739) (lf 499739)) (lf 106994141370981130044981282) (lf 3375457))) (node (node (node (lf 4630814725) (lf 13087637548) (lf 4630814725) (lf 4630814725)) (node (lf 12416589991) (lf 864790089736650804) (lf 12416589991) (lf 12416589991)) (node (lf 110514274869385) (lf 936849886958518284) (lf 110514274869385) (lf 110514274869385)) (lf 15906676909)) (node (node (lf 86321394720907) (lf 6715398548333900709904) (lf 86321394720907) (lf 86321394720907)) (node (lf 91277957943850287122169870) (lf 130852286586990) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 134152767569976) (lf 5839167571) (lf 5839167571)) (lf 17248936159)) (node (node (lf 10134659219) (lf 8264961085922410414108) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 747682760361295894) (lf 134702591025301) (lf 134702591025301)) (lf 1728667) (lf 3408175)) (node (node (lf 1286299) (lf 6715398563727063498796) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 140749837656120) (lf 4094074909) (lf 4094074909)) (lf 1876069) (lf 3309933))) (node (node (node (lf 1543626759) (lf 1008911880586788928) (lf 1543626759) (lf 1543626759)) (node (lf 828759099600830600) (lf 7896071254737473241142) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8560226109437932765320) (lf 101165002326036) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443662515)) (node (node (lf 6346382602072256233604) (lf 100065222246416) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 1098963530357309448) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509764628) (lf 16510484598) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3350935)) (node (node (lf 117108525670547) (lf 116558702215196) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957911) (lf 1703963) (lf 101717107957911) (lf 101717107957911)) (lf 1810637) (lf 3408193)) (node (node (lf 10551960965571011592206) (lf 7822284272944942678060) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953518256) (lf 1107994370387132486) (lf 12953518256) (lf 12953518256)) (lf 15906676901) (lf 774698305241579536))) (node (node (node (lf 7305658333200028598407) (lf 14362001475) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 24741897609229) (lf 8265060184905422045248) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 7305658333195195957270) (lf 130305886871693) (lf 130305886871693)) (lf 16443416757)) (node (node (lf 96216999387275) (lf 7084261378811794538524) (lf 96216999387275) (lf 96216999387275)) (node (lf 864788446912544912) (lf 1098963530625744908) (lf 864788446912544912) (lf 864788446912544912)) (lf 12617996332616565440534) (lf 3457297)) (node (node (lf 3691241495) (lf 7084360459103108497438) (lf 3691241495) (lf 3691241495)) (node (lf 3825655861) (lf 1044925283906158628) (lf 3825655861) (lf 3825655861)) (lf 193520556818524) (lf 3342663)) (node (node (lf 10773348923200854310916) (lf 7822230230848925761582) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115943860034904130) (lf 1099009161364930670) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 15638257863) (lf 878307490923020316))))) (node (node (node (node (node (lf 548871) (lf 13087506460) (lf 548871) (lf 548871)) (node (lf 15369347237) (lf 819750794927980590) (lf 15369347237) (lf 15369347237)) (node (lf 117111747322053) (lf 140753998405750) (lf 117111747322053) (lf 117111747322053)) (lf 16577781959)) (node (node (lf 110510650499207) (lf 5829873768000938803216) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403915789) (lf 12885540928) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 13959987236) (lf 130306155323533) (lf 130306155323533)) (lf 7986798647)) (node (node (lf 96217938911367) (lf 8264852999531353325596) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148170899) (lf 10403037198) (lf 12148170899) (lf 12148170899)) (lf 14967038151) (lf 3490073)) (node (node (lf 47830836371475) (lf 8264952079822667284510) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362543157) (lf 792724804284579878) (lf 4362543157) (lf 4362543157)) (lf 15101321425) (lf 3457359))) (node (node (node (lf 7158066364012550996100) (lf 878307491996762156) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290311) (lf 8265096203806836424750) (lf 12282290311) (lf 12282290311)) (node (lf 1035937878814244998) (lf 1153002877862707212) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 59930162339885)) (node (node (lf 24740957888523) (lf 711647911196475408) (lf 24740957888523) (lf 24740957888523)) (node (lf 1062946280693858444) (lf 15033172046) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12322920488879339945998) (lf 127555160834096) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1007731)) (node (node (lf 114908697059469) (lf 95667980976156) (lf 114908697059469) (lf 114908697059469)) (node (lf 93091568025198314593337380) (lf 828747553519894548) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1007711) (lf 3326245)) (node (node (lf 1543675913) (lf 8265060166213724373022) (lf 1543675913) (lf 1543675913)) (node (lf 1007679) (lf 1062946279485440048) (lf 1007679) (lf 1007679)) (lf 1876131) (lf 3514795))) (node (node (node (lf 10000375941) (lf 13087653934) (lf 10000375941) (lf 10000375941)) (node (lf 15637733513) (lf 7822338320538517733428) (lf 15637733513) (lf 15637733513)) (node (lf 13490512009) (lf 101164599672846) (lf 13490512009) (lf 13490512009)) (lf 61030076637231)) (node (node (lf 112711552835723) (lf 7895990169053459496976) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403519221927) (lf 10402988040) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309199059) (lf 135253084520516) (lf 16309199059) (lf 16309199059)) (lf 17181819102)) (node (node (lf 7748434236364146507923) (lf 7896071240443822080028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 1044920335768289302) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 6510321741) (lf 3424565)) (node (node (lf 10478020865789331144716) (lf 7527082324569524437036) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309039) (lf 1071964473856475204) (lf 4228309039) (lf 4228309039)) (lf 7315693637) (lf 3277173))) (node (node (node (lf 4765048839) (lf 13087801408) (lf 4765048839) (lf 4765048839)) (node (lf 1044936280432214152) (lf 112162400469046) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1053954476615417994) (lf 91269531746326) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7852679253)) (node (node (lf 7527046286980976582788) (lf 105562780467216) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1369121227842879504) (lf 10403020812) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16443482325) (lf 135255768875116) (lf 16443482325) (lf 16443482325)) (lf 3383707)) (node (node (lf 117110136283269) (lf 7527046288075924013086) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 15973179502) (lf 100617327796375) (lf 100617327796375)) (lf 6510338127) (lf 3547567)) (node (node (lf 122056462254222) (lf 7822338316140471222316) (lf 122056462254222) (lf 122056462254222)) (node (lf 565315) (lf 130855843618926) (lf 565315) (lf 565315)) (lf 7449944167) (lf 900827137522073616)))) (node (node (node (node (lf 1204357) (lf 878307491057238046) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 7527136368864564609070) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 6124994647185017716744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1621353597059760200)) (node (node (lf 13490004101) (lf 6715317483540607893520) (lf 13490004101) (lf 13490004101)) (node (lf 90673421238059478307651596) (lf 117660629778496) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8117504253868195217548) (lf 96768163708966) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577880247)) (node (node (lf 783713206245908618) (lf 7084324429206577840156) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8929043885775664726162) (lf 882790748645785614) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16577650839) (lf 3473693)) (node (node (lf 118208171532435) (lf 819741998834958366) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639157) (lf 1044926383417786406) (lf 12416639157) (lf 12416639157)) (lf 17248821457) (lf 3424599))) (node (node (node (lf 2483101701) (lf 918841537910636588) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 7084369478396991160372) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 101164465455116) (lf 57729259987013) (lf 57729259987013)) (lf 1639370194860736556)) (node (node (lf 42333143965709) (lf 6641602564839673528336) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026184060943) (lf 85221681618958) (lf 61026184060943) (lf 61026184060943)) (node (lf 123709085524113) (lf 17181311024) (lf 123709085524113) (lf 123709085524113)) (lf 17248919773)) (node (node (lf 114910844559501) (lf 7896017197248293535772) (lf 114910844559501) (lf 114910844559501)) (node (lf 101716973740181) (lf 1044920335634071572) (lf 101716973740181) (lf 101716973740181)) (lf 1810643) (lf 3309863)) (node (node (lf 153933104447496) (lf 1008893184392675358) (lf 153933104447496) (lf 153933104447496)) (node (lf 1466523) (lf 891813891691561016) (lf 1466523) (lf 1466523)) (lf 1892515) (lf 3342691))) (node (node (node (lf 13221666949) (lf 963877534855512118) (lf 13221666949) (lf 13221666949)) (node (lf 12416491657) (lf 963869282075787316) (lf 12416491657) (lf 12416491657)) (node (lf 15638012101) (lf 127552879132686) (lf 15638012101) (lf 15638012101)) (lf 16040943791)) (node (node (lf 95118293082253) (lf 7527082309176361648144) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384971407) (lf 828747552714588168) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929188018558074372242) (lf 130855172161606) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17248821441)) (node (node (lf 1946329093) (lf 7896125283639350624284) (lf 1946329093) (lf 1946329093)) (node (lf 31339772698647) (lf 11811553307) (lf 31339772698647) (lf 31339772698647)) (lf 6241755165) (lf 3359035)) (node (node (lf 85837127663780156267462668) (lf 7084369473998944649260) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806208975238779568176) (lf 140750642962500) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 6778560549) (lf 3449251))) (node (node (node (lf 13355786375) (lf 13691805772) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 8265096208204882935862) (lf 11611234443) (lf 11611234443)) (node (lf 12249124504285601153092) (lf 108861718052886) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 7852433461)) (node (node (lf 43433863553039) (lf 954842291477528592) (lf 43433863553039) (lf 43433863553039)) (node (lf 12953460911) (lf 828747552983023628) (lf 12953460911) (lf 12953460911)) (node (lf 16443416725) (lf 135256305746036) (lf 16443416725) (lf 16443416725)) (lf 3260681)) (node (node (lf 954862087049461892) (lf 7084333437505344225310) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107986675685277862) (lf 16509788278) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 6375989279) (lf 3260741)) (node (node (lf 1351843) (lf 1008900880974069804) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 1099005862830047336) (lf 1614019) (lf 1614019)) (lf 7986864231) (lf 10939924496)))) (node (node (node (node (lf 1204359) (lf 107212987547678) (lf 1204359) (lf 1204359)) (node (lf 30239724199943) (lf 105564793733166) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670172895966150788) (lf 101164197019656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040960235)) (node (node (lf 9597722763) (lf 7822122127965194256400) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125925) (lf 963882476215320652) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898083468) (lf 127554489745446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1112522164304265398)) (node (node (lf 9346855575561) (lf 8264916049926136627228) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 1062934733740933134) (lf 29140480991253) (lf 29140480991253)) (lf 15034138836) (lf 3440927)) (node (node (lf 118209782210711) (lf 864777995108745246) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 1107976778201088038) (lf 516157) (lf 516157)) (lf 942181) (lf 3473755))) (node (node (node (lf 4630618117) (lf 1008900885470511148) (lf 4630618117) (lf 4630618117)) (node (lf 12416508069) (lf 8264961099116549947444) (lf 12416508069) (lf 12416508069)) (node (lf 114912455614661) (lf 17181016076) (lf 114912455614661) (lf 114912455614661)) (lf 15906726061)) (node (node (lf 42334217805837) (lf 774698305979777040) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026049777679) (lf 107762542403652) (lf 61026049777679) (lf 61026049777679)) (node (lf 123159329702032) (lf 127555697705016) (lf 123159329702032) (lf 123159329702032)) (lf 16376496348)) (node (node (lf 936845489248256136) (lf 7527091322972686172188) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702322573461) (lf 140747421474836) (lf 134702322573461) (lf 134702322573461)) (lf 1827019) (lf 3440941)) (node (node (lf 1269787) (lf 8265105202209998159902) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 1062950677531951160) (lf 4362575917) (lf 4362575917)) (lf 1990851) (lf 3342697))) (node (node (node (lf 1543577607) (lf 107215269249088) (lf 1543577607) (lf 1543577607)) (node (lf 15637881009) (lf 123157382692916) (lf 15637881009) (lf 15637881009)) (node (lf 14027399305) (lf 140751448162318) (lf 14027399305) (lf 14027399305)) (lf 7986913395)) (node (node (lf 112710479093893) (lf 7084369458605781860368) (lf 112710479093893) (lf 112710479093893)) (node (lf 1071953480082866318) (lf 1044920334828765192) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 12544200348022960848916) (lf 15839395948) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3219847)) (node (node (lf 5704687637) (lf 1008892084881047580) (lf 5704687637) (lf 5704687637)) (node (lf 93694038668630720082395158) (lf 12349038648) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14832804045) (lf 3522875)) (node (node (lf 990878240020267148) (lf 100067101294636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1441187619047669808) (lf 1062958374113345606) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15638241445) (lf 3383707))) (node (node (node (lf 11208417415) (lf 1597518) (lf 11208417415) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 918839882334961728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323595) (lf 134150485868566) (lf 130306155323595) (lf 130306155323595)) (lf 134706483601589)) (node (node (lf 81604190059559036492267526) (lf 6346391615862070296604) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879686289) (lf 1044920335097200652) (lf 11879686289) (lf 11879686289)) (node (lf 47834326425623) (lf 140751448506424) (lf 47834326425623) (lf 47834326425623)) (lf 3244301)) (node (node (lf 3691175955) (lf 8264925058224903012382) (lf 3691175955) (lf 3691175955)) (node (lf 1515577) (lf 828752501791981604) (lf 1515577) (lf 1515577)) (lf 1826975) (lf 3211591)) (node (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1099008061853302892) (lf 1613893) (lf 1613893)) (lf 6912794663) (lf 878296495806578716)))) (node (node (node (node (lf 1335435) (lf 13087522846) (lf 1335435) (lf 1335435)) (node (lf 10847144912192639614982) (lf 112161863598126) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768159698950) (lf 135249057988616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040943787)) (node (node (lf 13624270987) (lf 6641539514444890226704) (lf 13624270987) (lf 13624270987)) (node (lf 792728653582860428) (lf 117661435084876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232104501263) (lf 101166881374256) (lf 52232104501263) (lf 52232104501263)) (lf 206716105818168)) (node (node (lf 1224988445433233416) (lf 7084333436405832597532) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 10403086356) (lf 64325255864357) (lf 64325255864357)) (lf 778333) (lf 3195173)) (node (node (lf 963870386419851410) (lf 105563719991326) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1007677) (lf 882802294390292528) (lf 1007677) (lf 1007677)) (lf 1892581) (lf 3408225))) (node (node (node (lf 9463472261) (lf 900827139535339566) (lf 9463472261) (lf 9463472261)) (node (lf 11879637129) (lf 7896071253637961613364) (lf 11879637129) (lf 11879637129)) (node (lf 14027399367) (lf 140751448145932) (lf 14027399367) (lf 14027399367)) (lf 130307497500845)) (node (node (lf 95117487743115) (lf 7084333429808762830864) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524510375) (lf 135250333098102) (lf 97318524510375) (lf 97318524510375)) (node (lf 7718215763) (lf 135252279214136) (lf 7718215763) (lf 7718215763)) (lf 16577847519)) (node (node (lf 12013707411) (lf 100066027552796) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 792718756635082774) (lf 134702322458773) (lf 134702322458773)) (lf 1663131) (lf 3178801)) (node (node (lf 1302683) (lf 7527055302971760164908) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 891820488761327684) (lf 4094009373) (lf 4094009373)) (lf 7315726437) (lf 3244399))) (node (node (node (lf 2617368583) (lf 1008913531800387648) (lf 2617368583) (lf 2617368583)) (node (lf 1044936280432230564) (lf 8265006136212335362102) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5302231115) (lf 129752305074196) (lf 5302231115) (lf 5302231115)) (lf 16577880275)) (node (node (lf 7526974222789667537028) (lf 7379562399781945344016) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416622125) (lf 140747891343368) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916741) (lf 2097360) (lf 14295916741) (lf 14295916741)) (lf 3449251)) (node (node (lf 117110136283283) (lf 117658213859356) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669491) (lf 1704091) (lf 135802102669491) (lf 135802102669491)) (lf 14832738461) (lf 3440961)) (node (node (lf 10551960982613777399830) (lf 7896071249239915102252) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441873584) (lf 140750777180230) (lf 140750441873584) (lf 140750441873584)) (lf 16443547845) (lf 878296495001272336))) (node (node (node (lf 1122313) (lf 15033172003) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 112163071557696) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510062301381) (lf 140751448227862) (lf 121510062301381) (lf 121510062301381)) (lf 1103514964915290292)) (node (node (lf 87420906365063) (lf 7526983236581629083676) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 1107970729880502284) (lf 1466419) (lf 1466419)) (lf 12618104422856248672278) (lf 3522833)) (node (node (lf 5838725143) (lf 7527082316872943042590) (lf 5838725143) (lf 5838725143)) (node (lf 4362543159) (lf 1062939682415673380) (lf 4362543159) (lf 4362543159)) (lf 193520556818524) (lf 3391821)) (node (node (lf 10773348927598900822020) (lf 7896017207143898185774) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926090784102505085681668) (lf 1108016360619688046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15638257831) (lf 918841536836894748))))))
set_option maxRecDepth 524288 in
private def p26025 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184a720c4ed1c8139ae2ff86128e9f1f5c3a783aa9c9b17f47264e3f83da38fa734c0db02d5399e2e88e4e9ccb17c4250841a8e7f16c432946fb869e391220ac3ef082903e607c86fb0ef11ca639f87289cc70d3c10f4e5587de012c72a4e618a1e0d940cf4e5f8c2a18b270fc5fd07e2111470f4e5d8b5a16bc0134e5b8552043272cc3e906aa388c7228e2f9c5e1dea72bc3f10ba2012c21d8e558916104a726c5d51c99394e28781a09b170fc42fd84451b151f2e2b986c68d1719741d944fb8bea0fa471184fb0ef61a2c3cd87ca9ca313c419e867e9c9f185c3214e4d8876184a725c3e70062100a724c6170ca539061f78e409bb309d41d9476b9bb21daa723c5fd07e211142134e41809e3902722c1ed0bee087a721c5770d89390622784149c7f0aac10e4e3d8552044a71dc77b1c5e087271cc0471b6138de3d8860e9c6b15dc0f24e3389da05aa3dbc6f30eb21edc307429385260eca718c0070eed38be3cd872e9c5b142428285409c570ab410e4e2980f6356a713c65b0bbe16ea6e5c5df09d6372a686c3ef1a1938961aa8e18987300bc0158c389c4717d427d841c8de31e6c37846078c0e01bc2144db583d636d270cc1ed1c3138860f682ab043a03dc39686fb8f921bea70fc50d08513876007800b0335386e005819c9c3317b4031821e88470fc42114e1780ea109a70ac20902ce0d220d1c44b0baa184a0cfc1a3002e067a709c3c50ad23682708c13d02d1383e22b85908e731f0c39c4e0d84d60af2705c09701b938260c68143068e0e52703c35f076538162dc80269c0704f40ce495181622542700c7590f6d07f60f58035050e07f26ffc13d02dd37f60b283449bf7025c0844df9812e03820a2c1bf028a15026f8c15d1be137de2ba81a0846718241194df5821a09bc04b82a49be70bd41f1475787561d9c3ab474d8f9e1d326f8c55b03a537be04b80de9bdb070c0de80de9bd7131c3314de9812e042a6f3c1f304de009a6e9c05b1ba5379600c85ba8f8f17dc20dc3e908351c8e1f48067083908062e682010ce21c8c3e0c7c10f8d378e18283b29bc30ec414f4ddf83e218142dd4ddd82221ba26edc0830e3f1c7c6ecc7d30dd51d0e3e4874289bf137c2a04dd78c1e08746eac1110f611cfe3e8873e9ba70fa420d80830eeb1dd43e886e89ba3005c00e810a9b9f09b41694dcd84da194a6e5c3ef08a2011420a465f8b76197c2a04dc9870632fa3e6c3c307a11b7e36f87cc88030f9c2004dc78fa21dd26e2c5330a7e123a6e1c1eb03f937063d9860e9b7f01ac0494dbd834e31e26ddc2d30ca536e611186529b6f17e43094db5863a171401c81fe9b6719f43594db1827a05aa6d7c45f0a8e11c2073c5770d8d038e071800d01cd36b62ab8407091d36ae2b986950d8936a6361836305b1369e0dd83c902fa077a6d2c1bb079603d40f04da38cf219cc2dd4da18b020f546cfc7a50f4e1d8a0f2c1bf03c9367613682eb05ad15ee2a2857a9b3713fc6a387169b33157435a41718d661ad432d85d90b7505b60b6800f02e11b5e02784108dab002436b86d49b2f18742334d95813611e40704d9385d60f72382c7cf0e0936462ea840e9b1f17140fe4d6787e2359a6c6c4ef0a2d362e28584289b130c341d94d87860a0dba6c2c04f02dd360e13c82fc9b0304f40d04d6d87e235b26bfc43f1ac535f61f781ef00a2009a6bdc4c50a8135a621d8d689af312042594d77963215026bacd710f6535ce2f1805108251dc63cd87709ae31f4c38f4d6f8cb61a5a6b6c50d087e10926b5c4411ad317f46b14d678a1a10fc2144727809a0cfc0b746dd8dba1c9a051c1c301450afe15f83b29acb0fc42124d6387e2109a6b0c60b05a9356e1f88d5a8e37081401346e58e36160437287a89aa715a42b789ee8e27354c3894d5f8bba190a6aec2330c0a18243644d5b8c16109a6acc1f10465355e0a1819a9aab09b417482d69aa71f5c3ce4d5182c605740134d4f84da0b5a215c3f1085535160de8d449a9b1544254848e9a971314279476d8eda1bde3e486f683ab06f40ea47838fae1e0a3ddc7c90f751d2637287489a93154c35a40078fa61daa000c0070002171c31684010f761f243b6478d8fae1e323c3c70b0f3d1b8637087868e6b1f5439a4d478dbe1e3a69ec1bd1a7935162af81d49a871dc43cd87249a83157424a4cff8abe33fa69fc7470f9e1c3269ec56103a934ee3b587d30f6534e60df81c3021534de13682d49a6b17ec3094d3384da18fc10382a09a630dd41d682da9a5f07cc696c1f5076534ae13682a29a53190435b4d2780e2042a689c3c11a2534963ae870b8faa1c2a691c203053d079e08381e6828b05140f247458faa1d12690c3f307ea15023f2c7e70fca009a68fc3010651347625e84d89a3712f427f4d1981b208341524d17860a345613683b28dcf1b9c3c684fe9a270c041ad4d118bf2343e2e986129a1b177c20a47ab8e3a04463e88728821f043c00a81108ecb1b943b246d38da61eac2ce473b8fae1cea685c13d004d34260df81e69a0f1d6c682c7d70e25340e1c983dc9a0316743d887d10f5533fe0de80db03a91c461e183b903720b7c1ea80ad0ec60734371c6e30e210f662b3858083a706f40e943d787b20e5c1eb4cfd837215241dc81ca8b0b06ec2b483c503bd160e2c2851f0b0533ee31083b10a81) (q (ReplayFast.packedGroup 6 0x117c2374f478e9a1c5a7a2c1c307653d0e2aa8f149e831b341f18f3f9a7a158414d86b49e7b080c79c8f3b8d560a8279cc20306853cde17583e29e6b033c69e4f338cde1a7a798c45f094d3cbe03980269e5b034c1514f2b82a2072a794c5a90c253c9e1a38f25875a0a82791c16503a53c861c983e09e3f12ec3a94f1d85e60f8a270c4e10a813c6e0c1835a9e33163c1f14f1788ce150278ac0cf03a938260278e0898fb0e341ee4c2384420b4a608c0791ac9303e63e8c1100ce01946074c1198fa308c0318c1098fb015c02c805b18f93c4e2e78ec89a1701c46854f118bee0872787cec9023a376a786c13f061d39c60398e868e4f13bc39341a580e239c40d24f0b805e04746ed8efe8e7b1cf415e4f098b8a183a754c0751d1114ae26a8ea888c3001c02c81ed0062170c36a8403080211842a584a70dc214aa399c5c5005e17b402a86eb0dd235c4088879703fe1ebc71d821f06020eec15882b50e9e1ccc147473f8b561cfa783c4550c2507e618e81f89ddf178c77744978b9e125a782c65d061d3c0e02584109e03163c09984b49dff17147644efd8136365a77dc5eb086600bc77cc5c51dd93bde13b83b29deb187c13b4ef38b62168433f4e518b8a39426e0c5c50bce3704764436b805601541b54ef18a1a10e46894eef80a21052776c7b70105140e28385030a813bae21b87c29dd3170c7714ee78bc611243e14ee58baa112c3e14d0d809e34323e1c04b0f853b8e20184010a9612f4770c4730f0214aa715c5f31c553b7e2f987ac9db70c7c76d4edd8b9e1002767c5fd1d9d3b4e2f9802b022e3b4a76dc5cd03fd188623186209db30c141b84ed780e237d276ac5f304393b4e15b8ed18106377410e4ecf8882385a766c12b021904960348125012e396a765c069024a024a764c0350502370a01dc03b063a07fa763c063069e087a762c58f096d3b0e3b986dd03fd3b062e78dc31a86100a75fcdc10f2d05d60ba80089d0b17146e0cd711b8114c623484b2892f00f420181ff09a23a12248c4910a62125a756c1111cb6391400e8eac9cb717dc03381111cb60872743c2d10c0a3562274c13d1d0e380a271c4e909c53af614c80998c3602623a8c7390ea103e62bf87530f3d01860308e65055e03e275dc30d1bd53ae613a85ba89e313c420b4099813209da75bc5f91c911db62e38095006e0a1405d876d08013ad62bc85169d671c2c67e4eb186ba0682731c0631cc53abe2bb8d088f4f185c3d34ead86960682755c15f028d3aa62e584029d4f060c20e4ea58b861f42751c0450baa104a713c34f1c4d3a8618381469d3f23441c388e29d3b157c0eb4e319c62107274dc53b091d34362788d0c9d3301bc6b24e9788ca028a74acb7b0a813a4e1d683749d231b643974e8f8f6639ea6eacdd51cf539e673d85c300761ecc00384029cb3017c73c4e3b8bda0872717c6030851389e3e38e239c5e3912710c5d10c25363e03085f70556363c3e34e098bb6104a6ebc0bd004d363e3be8731043935762bc851a9a670d2c0cf4d138c1610a23ebc13d1c111f562a4857e8fa7017c710420183d608023e8c5ed1bad1f3e2f88e3a89f7019427d47c583e235723e1c3ef1d1d1ebe02a8e788f5b016471f47a787de389a3d2c0671cb11e6e1f48e228df7019c37d479783d6363a0e5c1b90395076e0dd81da83c306ec0f041fb83d607ea0fcc1eb03f107fe0f581fe839b06e40e641cf8372073a0e3c1b9038d07260dc81c887fb0f9c1fe43ff87ce0ffa202c3e708091e4e1bc8d1283bf06ec0ef41dd8376077210dc1ed043510761f4841c843b07b410e476785d234ca20fc3e9083d1bfe3b386fe8eb31e9c3d247078f4e1c1a36dc7590db51bce3ac86f28db31e6c36c477b8f361dea3c0c7c30f011bf63e186fc8e8f1f3c3a347538faa1d4a368c7d50da11dfe3ea877e8eab1f5c3aa474b8fae1d2a37ac7d30de900263e880088cb31f1432c459d8f5e16723c8c7ad0b3914ae3cb852a8eab1e4429547538f2614aa1d5c75507551d463a983aa8da31d441d540098da2002236cc6d900111b6e36d80089ccb01847324e4580ce391270bc3f11c2d07f62e481fc8f8f019c3e34d9787e6365a6d2c56f1b491b5e1f786d69adb01e46b64d9187de36426b3c0791acd051e0e0814684ef07cc13b446787e6119a0e8c1bd03a1075e0de81d6842707bc109441187de104220bc3ef082d10a61f88428861f07d418744cf87ea133a0f4c1bf03d1078e0df81e288270fbc209440f87de103a6b9c3ef1ae534a62ae8d289d1f120c2094e8d875a0dba212c06b07e2111c28684249d0f03ec01347998a560eac74387989d1701bc744c6031ac5181e22383f10a16181a72ac5db1ca93a1e3d387549d0b0c440b747318eb21cc26ebc1ed055a375a741cdd50c1d1e3e295878f09fd3a06006810c9cff1e7c3c4c7d50f1139f669283ce88070f9c201421f83da087a731c1ed0bda398a73dc5c30c1d38ee0f68e65056e38ea1b5c117010508ce03b81f106d608ca715c1ed1c551e56295878f8f1e1f3c3ca4e798bda38fa73bc5c31ca3179c3074e1f8cb6177c7284e019c021bca3e4c0791c3d138e2718540884f17f41f8806f084d1ee63e987b88df31f4437c47bf8f921efa73ac2850b8e11b472f4e738e520b9a738c01d022539be27585189c8317547204e6d885a) (ReplayFast.packedGroup 6 0xebc02785d515c60d042dd831d0caa209436985ef0d1e2bfa434c5e70c1e10d42198af115e6013c7788ae3034e2b923dec7bd15cd21060e181bf17ed1ef6299853f0fbe011424a83b1054619345b38615174e070c0df87bd0b9207f439087bb0e8639d43168be50ff22fdc58747f9855e046417347bd808a070c0df8b7908da26fc157808b02122c22326cb670a6614fc0e181c11afa12543ef83b10546013402181c3038235f401482090c9a0a143de8ad1165204743fc8b8910470ab42f9805905ce1ca410e47f9838607046be8237035a2eb23dec285037a11b42e38e75137e24444e387bd055a1dc4200840502b22c8c562823b086a2cba326c615009a010c5608ae30c9a3e54575464d838606fc15685f300b2087439687bf0c9a044c57084a115e6069c57a8d6d15c91f7e1d882a30382070c41187df03de07dc6be8869004e3e7c3fc82851f3a2bec57582d5055a211a3fcc3f10a6614fc24a83b1037a2be45fa8bc517ae2b6416a8b91055a210405b87f895b317c401b823904762b645f5811d086220ce02d882d810620867008e7a8fbf208c1d882a30382070c4168bb7174e1f7c16a81f117f51f7e5d381c1038606fc4108f9b10662fd45bf82ad055e00d45c88b1703e2042401381150fbd20ce41081c3037e044c0e081c3157607c401383ef10653e6e41081c3037e2bec157811315c12e9e5d38f9b15f12ede416882307620a8c29f81c10a66070c24a83ef004e07c416a8831157620845d38bb715f12e9e140828516fd2aee55d82af05562e4a55dc53f0a7214cc29e8b0b055a35da418c1c3037e044a416c82307620a8c29f81c10a66070c0df8ba715da2ea45ba882d050e12541f7802703e20b545c38821056e044c586482387620a8c29f81c10a66070c0df8823174e2bb44348b75050e20b424a83ef004e07c42d78809170e2aec0fe8ba10e3a17dc0338111043a0aa4089883101ea2c32416cb75050e07040e1882d08da2e8c5cf83ef004e07c42d38413089a112c130486995da2e9c1d882a30a7e07040de8533038607bc6be8027092a2e7c1f8846d0b8e00dc5d0882f0ffe02b43f48fa710d210040488773159a1bcc7d14fa7885e10c45d2825315992ede5758ae115d20aac14188209047208c1d882a3176e14fc0e0853303863e7c141828515d207bc6be8027092a3e9c5f2886e9f4f0a141f88af3038607041418ae91afa2bc45758fa700ce17dc5988ac1006210c47d24fa78b6616b41d88dba9f4b070c0df81131a720aa408a8ed09f4337740414f9f87620a8c0e081c310762fee41e802697f30f141e9482d8382070c416882f004d2f9657a846d178120ce0df8833105e202c07a8b0f08da2b82598c1291a71208e0e081c315f2208c01381ef16fe0a041d882a310752aee6b1843d08760982411c3b105462edc5c88af90c8a070c0df83ef07e22f145eb80370bee019c4118b7f0502173c6e18abb0e39208e5c883f117ae019c2fb83ef178a00dc2d281c3037e084c4118beb04a62b6408e843101061ba455dc1111c7e087471e8b1690472e441f88bd700ce17dc1f78bc5006e2aec1d881b7037a10bc2e18b3117ca1dc43bd84030802106c20e854b08d612f42b587530f0a129c07482ab05a61fe405b882297cb019c2fb81c3037e1cbc72c821d162e0aa45f28bf782520422598c3ef178a0fc45eb842f0c1a2e44033803715b2099408e83390676020c5988bf70dd6001c2954bb78a7e070429981c303e2009c1f784951f3e2be47d08b7f046e08ec5db8beb0d362fec35c8bf89f430fbc5e28037037a0a0441787f7015e1f7e3ef8beb07de2f142e7803707e22f5c1238ad908623e823efc7df07e22f5c1f78bc5085e1e5c415872501221bc456c8fa380b6020a7cfcf9f1f393e8602d8f0e9f3f0a0c41e4f9d87e20fbc7ce828510793e760e081bd15e22bcc57485c7046e08e411d8aef15822bdc01884350bd6183c3d98007080613440d6816b15c520860e081c3104620840134f9b85062ba27ccc1c3038235f457885e703e23e5401383f115e610bc73282390c1e2b8456087b50062016c37880831f2f045469c4f95808601345608ae3035a08dc5774f9382fe07726d9c5591b653e46111822508553e3e05b81cc9f1b0f041ab83d30e9b1d343af4f8b83e607c41694f898a923caa7c3cd3d008e3db27c2c18f032a009a7b5c511098a147219fc33f1ed5340633a867b0b75199e34286670d3d189e31386251a013e0e2ba819703c916ae2d5859f0cfd3e062a48f729eff064c0f14f7d8ace3dee2a48f731ef31e1c2c04f7781da07847bac7130b050e6e37f87a881af035c0eb42918dca0782146c29107360a327b9c3bf015a07327b8c4b709213406680860e9edf158435a4f6d8ac2074a7b3c3b705be3d9a7b5c5e104253da62b986c49ecf09ac1474f33870e3cca7b2c5530ae21b2c2c84f6381a2075a7b0c2d7047a0b6a367c5530d9d3d7e36683e29ebb1b341f04f5b8d9a1aca367c6cf0d693d5e3308f0c9a8b17842ee86b68e6f03446a243d185de0f8a1d1c3b71eae1d741e883a307420a3c19487470e6d3d5e39a87451ead3d661d0832888e7117c2394f57851e0ea419447918c461ada36cc6d90f213d561c883dc9ea7032c05f80269ea30bdc101825c9e9f0c141a24f4d8a6e124a7a5c5db08293d26344879288df))) (q (q (ReplayFast.packedGroup 6 0x183c7008bfe88572d445638bfb10662ff46028ae90b8a00bc5ff86f10f6a183c2f285e908562c6a419cb51158e301c4198ac71a22301a6c5cb29034e271c5a04c0796a22b1c5fd8d8b1afe301c5a54d8b80b63c2c6434d7f8c1a14fc29c85330a7a3a547858dc100b2015402b8bd917162c445a18e871adb0d841334d59977e237c5bc483397f607040e18d7d178200ac5e985eb1065344e05380089a230fc468881a7138e2d12688c1c1038607bc013804d1659301e1408eff1e161c8402a80570e860b9c15489c710622c125ffc08300ae2ffa602cbfd07e207040e181ef004e0134600cae3034e2ffe4e38ae497fb07040e18af317ea17ac02d8d7d15e200c44164bfb823a2bd25fbc11d15cd2fd65748af311bf016c77d48b39a7210fc5a883b1075e0b5c5f588c11576182c6ac8d131ace142c1b8823707220a7c46f82df11652fae08d811d15c12f9603387d097af025408c806189420182215c50b08552f162408e4e96372bfc5c28f0b1b82016402a8bff172e209458d4bbd977a18143008b96977b2ffc3048b92976f016c20e4bad8d722ef25d3c1c1037a01340b54b7796ee2ff460186b918092dde5bb86ab180d2dde2ec865b0d5630045cc8b3b8c2e377a593c5db0ed92be62d48642938f07040df850d033922d62e185c5173e01445ba47df8382070c2db8e048f6f176c224876d8902104a3a0c31f0175175e0e081c31cb90c7e2e88f0681772d44000c00116c9001604a8119017500061d882a30fbe00040028ac7063e01145ac85330a7e011424a82850bad10ee5ad842f16c50c7e014853f0a660ebc56080450086010424a8af1174e2ba421d8af7063e1d045f2825b15de0d041c489c68e8317e422c8d0e863f2b8c5748af10a660ebc29e8afd068e13cc18f443b8b8e1e5c6b887b315ea115c7448af3085e17ac3074005800a2b9a05cc5f71f49001600087df00520ec4151811d000a10ec3a0805b0172052c58a883105520b445c785f7043a3e9439584311ae22f0c0fe805116f9052e02d85bf086617ac77640b980b60fa408e8285005202543db876d178601440278b7d165e07ac0fe871d0e42002437b814b01711db608e84310ed91ede2df84330bd61edc1b5474180521bd408e828517aa22d4395874105ce0aa457c804f165620c45888e591716069c0d686051ab22d0c58bc361175d2be629f8533092a175c5df48b58b7e14fc0e085390a6614f40e180071ae207f474a8d7d177e11b421a84008deb180c6bf45d788da27b221dc005023a0a1403f87df07620a8c29f85330926175c5f28be300a2321c0f58eff0e3a1c843a182e7055220c409a8b1300aa10ea2ebc53f0a66124c08e828500fe0ec41518139116910ee01481bd116a22243ee8be50152013c004814b165900162eb80010fbe001429986b6800b172476487210dee04741428029087602ec0028f0f085a344221dc5c900521bd457c842d089610ec787805b17a52be623484eb1b21272e2fc81a28deb11b42e985c90bf22f94309842d08823c3c02d8bbe8baf00042fc82850fbe0ec4151853f038214cc0e186f5139635f402685d70412094424a8af91e0e2f9257cc9c715f20e245934af9837a054448849cb805214cc5b980590d6e047414283b1054614fc29985d313962be424989ec95f317e40d1861316f210b42e3840115b31dac04149cb8bf211b45bc81a3190d1bd6000823b0dea20960e181bf05a2044a37ac9cb023a0a143ef80291612321c04a88250dd61bd405d846d16f2112c56c482580aa00a4412808295b301fc23481330965272e11d824516ed1db6236876c863f135419189ca80030ec418f82d705521f7c15181c3037e000457c802915b22c5c560804500862bc45d38ae90b8e0b9c6e18d710e812c5e14282e70e821ee46b88e7503fa2c5c028804515912c5e568804316f12b6629f853315f62b6c1428045092a2f1c236808b116900061d8831f05aa0aa43ef802900022e9c56c85c91b861c843a182e707623e5c16b400187620c7c16a82d70fbe0a8c29f81c10a66070c0df8d7d092a000457cc1150215000602681c3038235f41548029037e000457c8b1716760a1417387410f7239d459481a7035a2e465a08bad16ff0d8470e4b3b95e210c459d4b17838607046be80830dd21bb46e3874305ce0a1457885c71f3208ec57b4af995f62f1c142846d0412088411b89c713a20df45dc4001838607046be8af900ae016c0e181c11afa06fc58b8001033a066c5bf8361165606b45d74b7f80ae1434000c61515ca2d04142846d00012c5e59981ad046e2ee257cc05b085a2cec58b8af917b12cee2168af915e52c5e14282e70e821ee473a8bbf15f3182c70b4ad9974e2ba45c0811d05ce1d043dc8e7516f2013c590864d838206fc0d681a716ee2cec1b0819a863f193418f8b4a90d315a41484825835a06ac5908b3b009e1f245bc843116f50c7e18f864d16ce2e9c0fe87210e861fe40e181bf02262c1a3dec83102650c7e3de83b105461f7c3268b67174e14cc29c853f0a7a33ec0148ae9158217246e1871d02220c7c57585ef80b238aa18fc61515d217240148dc31ae21ecc38e81eb0022004c1d7886915ee17fc1228d5915de209457883e70bde1b4c32a85bb0ba62bf41a1831f139917be2f785f115fe362c579482595de2ba40f580110026) (ReplayFast.packedGroup 6 0xfc422681c103861fe456487e48ff30ec40948b0705a62b245a682ab14311db605d80b916be11345ac8b5101722d7c0ba8ae708d200dc5a582811e261c8437b800516622c1a394c3dd119105d605c817516be022c25941758382070c0ba85a50b4e009a0bac0bb01720ec40e081c30eda009c2d9872904a605d2394c1c303821db401385b30176190c57381c303821db401383f10bae02ec05c8b5f089a2d441d88279053e08e441f8729177e2e2456e82d5178e210415687f9161d20fe1d88adb07e22f545c783b105aa2fb442082ad162a1fe625088428e530fc41d88adf05aa210455d883f085e2e2c5888bd91cb21ca43fc4adf8bae2b761d88adb96620b4c724476d81760ec40f785b502e911362ed8045089a1db2564c43b16b12b0e2d985a50956190a560cd43080127f67428efe8f0b14fc29c85330a7a2bcc1408e9483f32dcc1558b0883470ec44fe4175853e190a05ccb510762070c0df81a30f0a2b545e98bfb01722f9c0ba82d5171a044c156813516261284462417583462b543c28bd300b62b6c5a88bfb15ea05d45f181c1038607c456e8c87048a2ecc56081f9004e0fbc5e08431159107e602d81f9009e10c45e041f98502020c78786eb0b9e35c45e081f915852b760d1817504762f8a204cb2d034e2d1205ccadd0176185c0ba81a30f0a2f8c2fc865315aa2f4c02d8adb0762102416980b91719102605d817503462f8c1d8840904760a7a204c5d11cce10246e24add834605d45f180bb085a2c6a56dc1c103862ba46be87bc88130fbc2fc81c1038607c401384090c250ffe3b583fe95a7020c6ee8e2a9587013c5964ac1965a06b45d947859c8e1e123f0c7c91679068e0ba81a316c510ae0e081bd009a0ce40b4432188922fd20d1c42b16a202ec1d885d103460a7c1908ac115b62b743f08ad304760b547368bd710622b0a56ec2050bad2b462fd86c8958b2bac5c98b8b17ae2c2a3f0c1ef0382070c1f8871a86430ec40d1829f08562d44190823b15762fac16b81ef0382070c102802702661f824fec2d510611ef6015803115e10c861d881a3053e10ac0e183b1037e044c11d82d4834702ec5a881a306422fdc21580bb03460c8456289fd0ba20ec43de8e6b05a92b2e5ac843116b51ef621580bb03460c8456289fd15961ef478c84b6959720c45a88133119127f65a883b1095627f416b8beb1596232646488e7159f0b7c45c4acb96a22fac1d882d711922aec12283dc958b11545624ac98b9e3c3a562c0bb0ba23ca432141a38ba2120432185a903450c865a8842b01760c8456049fd895634e2190cad115b60ec4564823b05aa094411d8acb055a2b7c3558acf03de2b44299853d15ba2f3c0268209158a13cc26a832113f92f3e0e081c3108e009a564cadb063e2b242f285ff0bfa2b2c56982ad00ce3c4c3d5821c885710ac3c24ae9805e00ac5744b1b8ba236da3c2c17516c50cfe026833e8e831ae45f9442b8bf21d020bac0bb076207040e1842b0f0a05d44598d7d053e2e0a459c42d1d121f7421a843315651f76569842f15a105d656a83b1038607042158b171afa0a7c3c2842d16a206fc2198bfb15ea30e46438bd303d60a0477f8ea91c5e1c7409a8b130a1a1f7444d809500aa05d45a24785885607040e18785116635f458bcad5086a2f02459c78508562d4456a81c1038610d42198bfb17822bd45f38c8717a60fbc1408eff0e421d0c17382ad171a07c47788027168a013c419c1a716591e16215842d16a202ec3c28833086a10cc4598af115e612047048c00916708cc3068bfe8467047429f85390a6614f474a8bbf17b20a0477f85db0f6e1204027840f0e422cac275874317b60b9c0d3869905520ab45a18bdd04662e2a419c3b10f0a0a7c215842d16a202ec1d78ac115b62b241408eff0e421d0c3fc8ac311662b4c2178ad10bb61edc240804f081e2b142758add068e0c8c4e64785885610b45a883b10382070c6be883315b62b442178ad311662b0c16b82af038607040f783f1004e013456281bd0f0920ce0e181c11afa07bc2168b51086a10cc5df83f1004e20cc459c3b1038606fc0898d611c2d20ce0268b29178e0ec40de82d7161e0abc3c2c92704120544501442b96a207040e18ac7106635f458d802b023a1e142158b1700b6020c37887b511652f1673b8e65161d22ce5b38e7716b110ae3c28ac708560ec40e181bf087e22cc6b1860b05aa044c0994ba780aa015c6b38b04962f047401581c3038235f40df8bd9177e39dc2e187b30f6a001c37884030106134402c8057174e2e2c5a18b2b033606b458b478588561e1405d8bc50dea1ae45ee86990d562f6a5e2c6f517bd2ace37a8bbe8f0b2b1c5a888331636047401581c3038235f42f5805b01061ba46e38bb709ea1e140e081bf179e1ae45e5879b033a2d023c2cac716a210ac4198b1b023a00ac2f58dd300b6020c3748dc7176e15ac37580070b86100c200854b097a11a423587851e022dc23c2c645036e070c0df80e902263e9425382d10f0a2acc3a94b1b96a22c6c6024b838bb62f12419c42b16a22b1c30680bb106600ac08e8b831afe10fc5ffcd5b04c12e0e2f5805b11be020c37887b50c1e39ec2de85c116f22e0c5fec44909022fd6275840e90672d4457485c5005e20cc5fa8b1b822a34e45f548338dea2bec45985e7022a)) (q (ReplayFast.packedGroup 6 0xac0418b8d0de21ed43db8bf6831302e403e807302762d944198233085601c40c487bd005600b45768af315ca1d0457d8ae317ca06ac2e08aef1c3e2bf20c4c5ed0172014c00580bb16ca020c37486f102221ed471d8189055a2e8c3db8e7b173d062605c80530bda02ec04186e90222087c6e386eb076201cc16a807101d2002c03f8b65036e06fc5ec8b49157a0fa46e9841d0ad613dc0c4810f02721edc2308bc6885702e402980bb174a2bdc5c78bed00562b4a119c0b9001608cc2158b8317a910ae2198aac827720cc05c800b16ca04ec2158233180e2ab45ea442b80fa2d9430b80b900e201cc4198053017610ac3f28af317162d0c01580830dd2044471d8e2505522b6c5ee47e5817602e4029883300fa01cc0388b650c2e04ec215800b0fca1d0435c8b008fcb17ac074802b0106374c37586e90222371c59c85eb083a15ac1f48b650c2e19140db879b09ee1e1471d8e450552062456d8abf08c21edc5e54785972e1ae45cc442b97aa2bdc5c78b47005617dc3d2808317e21ba456b8ada82772d9430b80b900fa01c40398833158a04ec2158bd5171e2d1c3d28adb17e110ae4198ac50172014c00580bb08561cbc37880830f7a00ac01687e515c510ae419807d158a04ec5b28617017201c40398e4915b610ac5c58b431c4a2f72215c0b900fa01c40398053001602ec3c2413b817201c403980530552040409d8bd517162b8471d413b8172014c05d83e902762bdc5c7802b0bee3b4209dc0b900a602ec03f81bd15c238ec5c38aeb167a3c2c0158b730fda226404182650dd21bb4215874316460b9c09d8d1295c302e402980bb0e5e1bc4041802b15cd2b165f1843317a51e165b2874100561e145c18b8f168e1e945f847858bca10cc46f80830dd21bc46e387b50c1e39ec2e08b450f362e145e58c03035613ac5dd833b0b551d0657b8ae515d62bfc21987a480fb20cc3c2807d0e822f523efc7df0a720ebc29e86630d561b123a0cb1117422bcc5b28aad06d61ba40888e59171602e40058ae10e812ab65568bd28e832bcc5888b6517b22f4c3a08aad885a10d45f98bbe8e832d941b586f10f6a39dc3db8bbe80fb2d943c288330172014c00580bb0e8210cc2f5807d155a00ac0418dd30dd21bc46e387b515d22b145898b190f6e2f12562c077160a19145624ae9817201dc5b284a1158a2d24570c6170c0a36e2562c0530f36085400d8ae1046e2b12570cb650d3a2dda562cbb9175a2eea556c5eb08662d940db8aad15c22fd437586e9000e371c20d841d0936127c57a87b70f7a3ba4578407d8172002c5b2807d0f7a00ac3db8af480fb01fc05c807d0bd610cc02980bb037e020c37481111b8e107427a8ac515d22c2a562c4330bd602e402980bb01061ba46e3841d09ea04441d882d300fe01f40df8e65158a2e1c574cd331c892b162198b650a72396456286170ca62b6c5de86c50d321aac5ca482b8b8610023a0c0b900a6002c05d8b65174a2bdc58a802b1706020c37481110e822d1c03b8b8f0f4f17dc3d6474196ca2e9458a8af70172002c5c18bd717da02ec029802b01061ba46e3879b0e822fc23c2c8330172014c05d8b6507622ba411980830dd635c43c287a704460b4a3c2cbd517421e143cb8b7a8f4f02e403f8261045602ec0298ae916ca20cc11980830dd2371c3d3882b11be3012415ce4916c91e9e05c807f04c208ac03b80bb00a62ba45b288330466020c3748dc70dd635c400c8ba516fa2bdc58a8b471e263c3c5eb879b178617345f68bf10f4e2fba119cde10172002c415823308662e0e6038be2846710b45ea8af3086a2f4c5df8b830465301e21984310f6e2f0a602cb091cca2e02600c82b17422c345d28ba90bce2ffe2508dd2906702e403f807b106609825fdc437164d2d065d28435173d2cbe2f98e2b043a0adc5864833817201d41d8807b05a601e4029807f16ca0994419876d16822cbc5d48b9f170e2c345d28aed086a3b4a597cb2f17f62c6458a8b0b1d4a2c3a5fdcbf50dd21bc408887b517ee1ebc76f8bec97ef2e3c5c98e7717112d0621b8bf2965f2d942168bf3165e10d45a0842b034e2ca2419c07f017201ec1328079001602ec5d18bf7085a01fc5b28b2f162e2d147a584ed10652cbe5a3842b034e2cba5fbc05300f6286603c807516262d1457a8b8d17ea00ac04a82ab14312fd61b58ae697e712046b94beb958a2e1a5d9c1bd03862eca5efc6051c912f3e5ea843117852ece14d80dc9663121c6f64adf8a66190c2ec86b295bb07040e185b30b6a009a56dc6010ca52b5e15481110439286607b86e8905302b441443218bbe0c8237cc04b090637b22cdc4310835086e0e081c303e201ec01341858b9e00f46ed8dc281ef07b437c8111043a086c07b859b030a0022429c5d71ac520c603a8830908716fc307482d962e20b45e0484197462f9c7158b8c907f341c1e9482b974a10cc5d047618e721d823fcc5390d8d1f960e081bd1c651f7e35c81708fbb0ab47398e2a8edb180c724446b88d61d520bac7dd15ad02ee05c8b5115ce046408e8b0700d22b1a05ccb5f0172115c05d80b916be11341d8876d053e08142eb820703de1f7c0ba86390b760fc41298ac910d51db605d80b916be11345a881c103861db40f785dd008608e41298213004e0fc43f28d031592214c172882a8fcb) (ReplayFast.packedGroup 6 0x2d8c2198435162e06245df813b0016011c6c5413b87e22d940de81c304362cc40728b89024e09e414e85ed161e2de43d6802f0f561e5a03dcb6300fa01fc5b281bd038604ec1f8807b005200c4017802d043606240f580e50a562afa03dc13b00fa2d940fc807b06c210ac03d83f10832086c0258ab317810d8603e813b03f20fc41b0821b0096011c024841a86c301f409d81f900f62d940e081c306c235f42958c8717ce2e8c5c685c50d510d865c4846100b22e7c587811b06c2020a295c5db1dd50d865cf8abb0df101ee5b28189014a06dc0de81c30016014c03d807501ca37b43a0829d022a2fec5bc8083156e2e243998b0e83f304ec03e8b65076206f40e183f706c214ac005805300ea0b4c3a084870eda2cc4072811504f20a74041818516ea07e437c474197461ebc5c6452b86c204ec03e8b650a5610ae2158b8d00b21d02215c3b10eda10ac16947418bda1d023d7cb1302363e843d7474196ca0ec43b68fa505a514ae1b085c307ee04ec1f8807d00fe14ac5c38ba300b21d0402482608e832d9424381c1037a070c598802701ca04540f78279030a2dd2295c461157614ac02a86f90e3f046c04146f98dd21bc408887b51c762fda295cb0b0a561aa602c87d088c301fc0748d390a56045409385e7171a0164416436182760fc403e807b0436011c230811516a2046c1b08d3916050d8637c83f10436012403d85c3023614ac35485e70f6639e46b883608df301ec41286f51746193608d8b1288c301f409d83f104360124023807b0b8611843268b2d1cee1bd4599464d827601f42e1864d0dd6001c6b8840300f60fc410d80490b860d82326c3f10436011c02485c308c2182c03d808300aa193441286a99cee14aa326c055174e2c4a295c53f0a7214cc29e8d7708562f9a230c00b0f661ed40038d710de2100c041805706c2271c58e436186c2193220dc1bf16f22ca42e28bc70bce183c3d98d711b6a069c5c8436182ae07fa0f5cb791652177414e82130672099209dc07d16ca04ec30b836103d600a4018802f005a06240de81c301ca0a745bc8b210bb613b420b41eb96ca06f40e1841b03d6045406f8b3101ba1aa413c829d0ee6118464341eb88362d94295805b01061bac00381eb0d5311a437c41eb80b6020c3758d71000e2d9405281bd0386039413c829d0f2e07ac64387b716f114ae5b281bd03862f4c2438b31024e03945888279053a01545bd80830e3e1e5a20dcb650c2e002c02386a9083611a4066852b000e1be641581888d530124023800b04f2032c2958d710f2e2d2a295c52b038206fc37587770106046c5ad85eb083a13d469c819d1606069c582452b838606fc02d805900aa2e2c58882d10211106e0248047009602940de81bf01c6045420d86eb0106016c02c805716562e2c5a181ad16fe2eba20dcb651ae2106c5948b790b8a07fc32183230bb22f2220dc00716ca07ac595852b17b6176432141eb8b860f9c0db805b0bd6020c6e986e91b8e107456286a70d522ac40f586d286c32d940de81c31742016c20d86f901061bac0038d710e820d84072804b008e2e7c592852b17561aac56f474196ca09e414e879716e91be60de81c30fc9106e02d8b65037a070c08a841b005200c406f848b173d106e08a8b6508361be2230c6dd0f2d106e08a85eb156a02940db81bd0096012445a8b9f16ea118407182790f2e1c743928dc70ee2106c20e840108be15ac774446196ca0d862438ba2827701f45b2813b022a0d845d08ba900b61be401484608df32cc45d144618bd62ad40528b65036e06f40258049173e2dd45d1848701c609e43cb871d0e4a371c3b8841b083a127424c8ee886c304545b2853f0a7214cc29e811b06c211846bb8be71662002c69c44618bd62d940de8461031237b407180290096012413c8b790b8a3afa230c5eb00b602940db81bf006239dc2e187b30f62001c6e3840108361074234849d093237b4774800b1bd22aba1b0cb65037a2f645e9848716621be4071802900922efc13c8b7b1cee35d43cb413b80fa07040de81bf027607c42308aad0fda2f642f387411cee170c3d987b5000e1bc4201808309a2014c02b8b4303360d845d781ad1c722caa3a0cb650382070c5df83ef0096009c3a080531df11fb60528b65036e06f40e1805b0bd6374c04186eb0dd21bc40038d711b8e1ed420e87ed157a2b4c5628bc71066122c3cb8ad784f20392562c56b0b862b142004ad3957a15ac05281b7009601245e38b810b863b74562c45f1dc51fb65b284a11cee237c3f6804b009235623f6c189037a070c3f680df01ca049c55fc29d190d2ab60f88b65038206f40e18029000600c401788330e8201843f68073004e0fbc6ac829d01ca121c5e047418a7e06f429c85330a7a070c74a8741177d20ce0de81c3178e1d045c047ed837a070c58787411611118609d807d16ca06f40e1846118021f9601487e488c301cc5d1842b824e34e209dc07d07620b5409d805908562e845d487cf08c22c323f2c031005e2e7c5ba874189160a740724461837e2e8c093810e885704ec03e8b6700b22d940de81c31c561f443ee872f0b8609e43788083005208ce0728189890e122c5e0413b80fa2d940de81c31716237c5b9829d009203942438b8c80fb2d9405c80bb0016014c419807d00e604ec119818915d6)))) (q (q (ReplayFast.packedGroup 6 0x17c71f46598d4e19623c2c2e90f091d0e1df87428fab00f476e47cf80ce3c42000c2dd00011ef62ad8f228f5f01e4778479b80ca1e6a0f3c1bf03cd107e19b841e86c3177c1b0421b87e2086a3d6c5610d65114e2298ea28f0b19441128d368e87153c7c747418a9e39f47c747298a9e0f4c6928f8e8df31524376c3bd0afe1e1c7c446a983aa3e1c070464d83a6075404b8d508bff08841b645d7876e0b941e745d18a9a3dca220c54f0881164e18384508a5705f42c244f18aca1f52259c38b07ad125e6cd81de891315b40bf81de88f70be41f1446181d2078222dc3ad04060a82228c2d505ae025c797444f9e4a0d0a223c6411b31110605781cc885711ec2448540884f1854325441f827e3c1220dc0591c7510260038d71092d0d8602784f08647114c21342e7807a173c201423380d636020fccae7022e2c1a0e1c32303fd06de2ed8bfc834709241a240bb9d06087203ec0710225014e0148b65008e2eca014c1a3005201bc22380bb10a500a60148ac716be02ec03e805316ca0ec422681b705ce02e4036806905a607e40e18b5083f301a458341c380da2b245a682ab010a230203ec0530346114422b80bb00fa2f8a05dc00b007e02e203ec07d01222d940de81c301760a7406e407d80fa02ee04480b880fb10b404881bd0386037c23480dd04f22f042e18c87007a14aa03dc0670f9d014e014805308b62b1a029cb650ba239ac5b285d11b6e2d942e8802907620b5403d807d034601a455d805303f2021405d83b1115a094c14f41f9817609e4042825b0e51014e03e800b034606f40e1805304f2021406e405396ca01f40058053034606dc72a808516ca06f40e180dd053a321c5e0813508561c720dbc12d1661068e0148ac6826b00f42e78dc280fb00a45b280b900fa00fc0fc8ad480fb2d942e8807c80f70ec416a8acd17422e1c3a0807b017200fc03ec5d70c2501ee5d08067175206fc034806b161a2cbc59f84a1056e1cbc4b8877b02fe107a014cb6500fa01ec01485ff034500a65b2807b00fa10b458d8b65005201f40db836116a208cc156813486c32e2c2188b890f6e2e3209acb65005201f40db823307620b54216807b00fe106c1b08e551c8202e405d8441026a01c42044441837e043c4628b1309422f4a20dcb65005201f40db807b08c22b2a173c115166202ea119cbd908622f1c3db8be6836f01f42168b6500f617f4710407d96ca01ec2e88233036e17f403e4233846606de0db8b5a846708cc5a8802900f62d941f8821b1cae12cc2208d39022a113c5ac83f10436070c0e0802703de106c0de803101061bac37680070e863e9441885930552100423480e504f20b9a20dc41b1711113e02c80570fc111061f880290436110402c8055161511061f8802904360ec41698b5109662b74119807b16ca395c2fe8653089d106e0de81c316e6110420d8184896708cc03d8b651cae0fc4014821b16a20ec4029807505a6113c2fe8e48889f19345e0884100623e82220cb73171200bc56c8edc846706dc5a88029017202ec029801b17a6086c50c41b780f606dc015802d04661ef47208ae284672d9403d81b7005e00c41198b79089e3952119cb65005206dc01881bd03860a7411941b780b600a403d8b65037a070c37c84b3036e11842438b31024e039408a8279053a020c3748dc7180a06145878e65178d06de25986f900b62d44014807b088206dc32680830dd2371c5898e6517cd06de11d81f1014a07040e181bf00e637a4013811507de016c04186e91b8e1bac00381b717ce2ae45e08c870be23b742e78dd3083a117c24e8ee28883016c1d881bf05aa1104087811501061ba408886a888832c4c2208b8c896701ec2fc8b650c2e1be402d80290ba20ec40de81c309661e1408a80830dd61ba400381110ca60aa478887ad05a6377c3d780e5047611a424387df1dba321a3efc3ef17811ebe1f7805b16ca00a437c8785022a09e414e8b59030a2d2a3d6c2d116991e160de81c301be190406e473380363792259c5f90c2e16dc2dc84b28df302e45b2807b0df21ccc03880730bf2185c02d80bb01061ba46e381110ca60aa47888b3d0f361e12399c5f90c2e0ec46dd85f90c2e36e405c46f98df2016c05d80830dd2371c0888b5100f61eb439987af0b2617c457d8f0f047630123d7cdd30f5e11545f347af8942115458947ad817201cc0df83b105aa043c03f845502711d062f885f717251be65b2807b1636016c05d80830dd204445a885d10df239ac399c41917d62aec78846f980b602ec04186e9022202e403986a996ce38ac5a6452b8802350c6e1446188962c9a20dc46915ad068e2e88e6c805300a45a841898be21182014c07b0052002c05c8047048a2c7c0d68b548053106c0c4801100262d9403d85d10a56002c05c804b17122e2c21880291726068c2f88b0b08c3046c5ff441b831200440098b6500f6174420d81f908c214ae30b85f90b76185c0088013096714cc3ef4461842a00a400581a31626110602c82150236020c374842b822221020fcc00b01721744243845503f1106e00580b9009617442168361090e07e618f85a90c86032c0fc4361978210c45e941f9890e12ca0c4c18900f500ee2e7803a83d7055c0a9888c8313002c723413b8bfa174403ec4410c2501ee03f8b6500fa01ec2168e551682) (q (ReplayFast.packedGroup 6 0x2e8c1018b1506a615640558377071e0f5c505875b0eba29cc682870b0882287446289a7037e15dc6848bb303ca1f5c0d084c50a82027c56e40ab86a613445e58b150772008c694820304f20c4479c834905fe0c140a48a0b07aa1d6c3ae8d050e961c2c5a081c717d602ac1bf8cbd190608042bb8657159a07921a9cbcb162a0ee40118d2906a516564b080231a521adc2ac820317da2f2c41983b906a7256c385875d07ae0f541bb88531415008e1a980230c460ba40148d170d562e8c5488b0919820cc468a435392c2008c3208ba315222c545fa4023822a080c5f6859500460ddc1c78a0b10660f5c3ad8d0506a624945fe893c86a7080c33e8bed00460e3c2ca8a0b06ee20cc1eb875b1a0a1d7438583b9022a2f545138a6f118a2fbc4d940238b2a080c5f68bf1088e0454188883300462c245058b9106a6320c65c875b124a24f43188d050c2a231465d89070d7a2ba2011c67d04060c141a08b1117862e7c011801102d50d4e1018bed17e204542ca8bef06a516561018bed17e211a433e8ba304f20c445ed8bff067a317c62c85c903f61c843dd859497ff2e8c42e885f04062fb45f8867d17fe0e0c52f830506822e7c588c27116e60a940e08b10973f0c1433d8d01156a2e7a5ffc20317da045433e85170ae62ba45a14bfd918a2fbc4834bf79a4a0f4a5f8cbcb0cfa20cc5f84bf58cfa256c385875d09652fc6516896107860e2c1dc8e7d12b5125e2b6849697df15dc5744bed84da0ba41504beb8772072c220851f1b4e269a5eecf6d067a2f625edcbdd12912ef61e48bbc97ab15345ea495b87722f6c2a6895a97c72f8c4a44be78ac23db419e86b697c70cf433e8c5b17bb054c5444bdb87722f544ad4bd98ac234f414d86b697af15341dc8bd582a6072a036c06900da0b4a5e9c4b519492f2e5d18a9097930eb419a82a09713390c07385770c022e225e3c2d300422cea5e2c6cd1e6d0cee55e82a10a660cec35b4b97841a2e5a5e1c013004a05aa5e0c67b0c7a1ac25dfc0af03912ef63848d05158a2a121b6c30506d92eee1c78b1a977302040d94acf80d62b3a14bc29707652ece0f280711a112ebe6478c45056e32a25d6c06b03352eae01f809297530f745484ba7899e15025c9cb93174b01ac0d04ba385ea340a5d0c149068d2e7e114836e97330e2c64f4b9781aa0a7a1b8c19706e105962ad8164972b0f041bf83d2963715dc58d4b93860e04f41a04b9187ae0f541dc837f12792e3e34a86c88c670ee41db89168c5f11cc55345958c6616543174b41927a0ee45a0484390860d025c6c6510c9e2c025c5c3d707aa0e041db89d48ec31d847b34b899a4205c25c3c67d068d2e1610483408c13194416a860915712e0e31b863d0b752e064fb85d115512bae0528117053e09a415c463184f211a43208cb90b9207ec575863096ff0a94355834886a7282c58a83b907aa1d74385875b1a52190433e8b7f04d20eb41a081490396148c2a68a2714de0d4c4d94b7f854a02940e6854d15510d4e075835296fb0f3c2eb83b9122d2d0e08a8b4296f70f145624593875a164a45ac96b1aa622d2297c52f0a7612525bcc1f516052dde0b9837096eb14b47a64b7384e20eca1a9c1bb1a0a1cec1a9874e96cb036c74e4b5b920e03ac4924b4981d23aba5a3c10f18892d161e581e0961707041838d1484cf041c585425f84be01b41334b43821e26bc6234b41927a11045324a1d924a110450e4b3f841a37ba59ecd09012e2b72599cd09013a2b72598c10d03c52cbe0ad8161004d2cb6012819c965715bc6d34b29875a0b52593cd0707a927be1e2838b107e122245ac96b116a27ba592c3c3078a25da591cf8503c92c8630b82a0963b29cc1c08cc096371f140398eae96331d6c58bcd051b4a2a9a58ac2e314592c4e0c181b09623011c7344b0f876609c43294b0d875a0d0a585c105004d29c60f28145034120e6538817f1321198e1848662906f20dc41c85ba8e0f06c4383876296130dfc5394881910a22042dd4b05892a11242494b03860e009a580cd151a5e0c242dd4aff8ae6145a1a9c2b906a6076a55ac69315692bf6231846504ed2bee349868f15ef34bc75c83b294d729ac076899095eb0f141e0899093830b8c17289c094170f0c50548b5878a22d2579cd2507ad2bc613482a495df080c1304a0b8782282a196c3b3065a0a7a54dc3090765256e4ad84411535168e2d1859f0d2d2bb6421834695d71eec3904ae983ca3b5c6844ae5876634bc13885ba95c7043c62289af935e288c0768976935f03ac07789ae95c320fc6d34adf84de043256ec1e51a1201c40864ad98096105a56bc01d03412b563d581fe95a712d466f4acf80d2078a566c17306b52b2e04e8276958b03b42b781e0957f0b944fb4abd85422aee19683b290670b741718a2d040620ca55cc5770d9105960b281d6956f19442dd4ab58d1e16ea326c55b0c992ace1c58cc0956309c43104aaf8eca0f4a556c36503c928661e281e0938f036c151497181d23422462c0eb02fa076a460c64f0c4122d607681e09167062c2b681de8577191415d4853860a3ce2421c3ad054921061018266906709b415048318bda210a416c5671eed17364598b1689b3151426c41c38b9a070a412c2e3159d166e02d859a8fdb15b47c947e5877a3caa3f0c03d1d811f7e0a18eb08d4f) (ReplayFast.packedGroup 6 0x2ac57342bf857e15743598d990c6a0b140158053060a17fc69783b305822e7c7578dab00362cb2162c0230056014c5758abf060a045412f8c9f185a02ae1c580aa857f00ac029811500460c14162825f86e22c42029c02b00a606fc697825f0ac23db47c3815b0aee2d0c7574295822a0b6a12fc02b0552008c188825f07ba2afc57482bf052a02b44b042c58046045448b828c84bf00ac02981bf1a5e008c08a80e3163a15741ee8ae90aee3abc0f381e51c162afc0078049008e068412f84050d6e0d1c31d8635061216ec55b82c4880b06fc69786750cf60cc455b8af7058b1a4455c425f9d5e382c024803f037e34bc071895b163a327c12f82c1058a0b24355862104c62ae42fd8d0084bf06fc2028481076603747058307002a34246fb81e280a7008c0298d3d062200ac15483dd15d22afc15f825f01560f145be875b1a0a2b142e88023116917460568956857f30bc6168249047a095c12a8c29185630cc56a8c08851b12d461840ab93c202b44a4405387ba008c0528053037a15847b68abf01560cf419786b70766188c1348a8915ea2e2c3ad875d1a0a1cd45c288b48157174423480ab00560f740298ae900462afc7b687bd0ac206f40528311193e0afc35b8cbd0c46122c28e8a89196210b457a8b8b0b961d6c3ae8d050e6a22d4146803d15810afe23482a9066e0cfc35582bf0766320c65c8c9105820b0c2e48c471976017c30a85f3043a1cac3dc86288ba300ac1ee805315d23e1c7b681bd004604540708df904e60ecc1978c4714d6008c1ee8ae900a63db40ad81151682066c01581bd1f0e038413983b3065e31ac0be89ba81570f740298ae90156330216dc4b519690a3e4ce817d14bd014e05283dd0056008c08a80e3163a15745748abf0ba21adc311863b0c6a121c24582db15c6092412b8a890c662bd45c8875b0eba3414385873500a634bc45a8ad1051e09a454d83b3156e0cbc7b0885d1702146a029c3af00a60d1a571c3dd022a008c071855d0ba21adc2438abf19492a261ee8a9085b72c742028b5509022a6c6978e0b156e16ec11282da8ba3008c1ee8abf0cfa174457a8ae3172117461ee899d1292174452f43dd87260f722e8c02313c219f45448bbd0ba12e5e1db828a8347068c1a34ab78c9e2ada5c2c3b7051d2e066f4807500d211725a1cd2104cd0b5616b82d500e637a25a0c0150016038258ec02100260372588c4051e8a0372584c67d0ab21ada513c11501c6245c5134ae987062ba2580c7bd0a2d2bae1778c7c95ab106c2e2802f15a90f7601582ef07b92ba65848a5e959b0f041e74abf957e2a424dbc18302fa26da2d4c5b10b521a5a55dc1f303e20b52505c5730d9127060858f8a8327064c0c6802692a301dc169460787922b12240c04700920d22202c3ad04e603741b8c047170900ae1b8838f00460dc44e08311022a254417e8acd1a7a30b448b84690aba181c60a8117005631146528a0b0d6e32ac31a84811942172c5658abb190207fc39287710faa101421684d10a392aee5a88aba8c0f008c5668d3d06e2270408a895105fa30b448b855d08d20c44127825b1902329c01a85c503fe1c943b88a0b0d6e32ac34c8cad0c0e328c652844d194210bc3ea4a0b822a254401182fd06e227045668d3d06ee19f45f18a0b16fa2b8e3ae870b15a32e044b04ac1958207fa567c5571af52b36011811512a20bf401183711382045432b8577167927ae005810c92a30e4c1b8491792a2245c05789ea815702ac3d64a6f813a3bd2513cc2d07b630da4e0c39304311d863b0883292d715840de8f6f1712185c073495b8aba366431a8b8892a302b44a848c58d123c6a42ec4c509e6144c72a4853899a1502419c3b707a91f5e33e8dfc8577085415d47818e2e1b6638281b08caf045457142199382086450a462f82923db2306cafd0765026604c83b284330b8c17089e0842f086410b86d88b2715d40f443719eba008c08a82fd15222c545cc43559bf6002c7054353860a0dc214dc575032e07a214ac02313ed0a4e17089f684bf25ac05689068047008c0de829504be34541978f6c84bf0a54011856105261adc31b863d1e72221418381f504da0ba45cb8203053e06f412f85930bf22c0214ac0230ac20a4c35b86370c7a06f4101835306ee0e3c5e58b1514160f5c3ad875f0e761c1436f862f0aee2c6c6908d2f05360d1c1d9814902c2056c14a82991bce2b3c130860d06a918c60b981b086ab28b45398355036918be0118bcb162a0d4c08a8bdd15c50a6e2bb820306120c1c19785bb03ae080406a80c305360984567802686ab06c4351835515d630ea1a9c02305263ce41828353162a2c245ec8c9e86a70a4c0118bd91751097e061829b04be009a149c0230156080c1498bed0d5618dc01181bd1a2e19ec33a8ba3163a217c42e87850b750a4e01180ab17960a4c0118561037a34bc1a98d21071615dc5a145958aee3482149cbcb16122c5401181bd1eda34f464f833705250d4e1828b73173d08062fc8ad081570cf47b6402392c2165431b863d0c46008c694811501560ba401482010ab20d4c3c28d1516020cbc1fa83ef09e50d4e136820305d20a7c79c8e15061237bc06f8bc71aa9080605585950c460ba41368203053e02945e580231a52256c38787811542153c31740ab97960ee40118d29022a))) (q (q (ReplayFast.packedGroup 6 0x6f455f826d076604544dd87071ba22a9c076874c8633026416e83e2862b026416e8315157e086408a85d08133026465742f5936e20e2161c3df0ea1026601182190f5a3dbc2ec81bd01320bd418c86c30c2e0b0c32883b30cba220218cc31904310bd604c82190f5a3dbc2ec86230cca045432d8f3f05fa0bd41bb81bd072a3db469e869306be05240528dd915ee20dc42f83a310950bd6459809984321eb47b783e105de0bd40de83911eda34f420f80989167008c45949318ab60752492c39107260c3a3a6c11519fe1d3248bc219116b06f4697896a916718cc660473d86d21cf2160c3c105811e4e00689ea8ecf0034005810a8cbf348432f474d896a3132149c1bf05251cf60a187068c6718cc54847078cc20c3a055c3c9015519a62ba8b2287bb05f41ee465780ee355a319c38714ad181e1da83288be71d6c41940db81b62d9414f814903ee0c922e8ccff15a50c6608a831886ab0d5452b451f82ae3472202c26b07761b4218ccf3f05f90a567b68f8702dd0a3e7b787ad037a0f8469e8f6d07c60e4420f828d85de0bd404c428b87220f82144c7350da20c6414542198a3e18cc10c874d052a0a2414780230e7a19a2144c0230be61ae4144873d14ae0e1c4dd8aa7078a20fc5624289822a0ba42f987070c8a09b461180e90442252442f899d0c0e0a241bb836f06e61d9c0388de905190a265428023148205442b7802314820ef40e387091a0a1e0c5628f3107420a2453e42958a3e08641368633004606fc69787930cae008c3c985d104da06fc08a840507660e5414a47938aee07945d9826d037e17cc7c183b30fbe1e4c1c58295852a22143b347938046290442f83890ece0a52202c1bf04da0ecc3c282e91572353c69b8661020a1014187800f01be2e0c69547679a521d9c3a8c65d156d1d3610c8115088e2b4a39ec3b5077224c2383c01f00322702334caf50046295c4dd8aa714e62b141bc8d0704c5195e1ef83b285830de4160451f92c219a4383851f162a195a383c02314ae19a458a870680a70ef4029451f8a3e2582399c1f715e10a3e011828e80a7014c15f428f948217441ca828e8a3f008c52b86330e660b741de873d15222c941ea83bd0eb61d74682870b088228744d380eb03c2147c3f2473d87120b74399874d07ae1d7438582bf1552086439989af02a21cf2084c01f003204223a6c633022a08640118a15133a03ac0a8873d02da043c620473d9a52045408784ef18811cce4b080230e66295a39cc6890d3d1cce33482dd0e0d1c3e31b863d156918a60df8d2f0c511c1e2bb838903ca05cc0a8870707ad1b660a881b08cdb007400b810c8cd318cc54844058ece1012319c2190d9a37ca314c6b50c6e2e220c5c3bd02a2062c3f24289877a190469482a30cca02941444607814a02bc695864114f90a3e4a4828f02a231ac3038c5c8ba318a42e88a408c530e1c1be8a5e8c0f387470845f385d2088469b4481860212022ebc4b719bd12061bc8f8c880b09b411282d10b7618e431043df8b6e009418743d1870a2fdc3f24159962a2a42029c15900a5081610280d9054d08664fb821912c1097e12f8a7287530fa4202435b82fe06c210cc21900460d6c52b8abf015a0efc1c383d70eba1c2c1d4435b84322a421aac37914e50a3608a828c868b03b43f642198d9a0f4410c42939a5e256a144c053038d08664fb834500460a4c10c8a1512ee28041e28a23158a3414144421985260d1410c42898eb60e1c2eb42198432045417e828916b62d1a144c219022a2d4c5a7826b004602b46168355188a03ac4c3899d164a12043ae85d706b60a2218ac39107bd0a4e149831512c10a4e1498a2c862b008c52b831514591676334866d0b3914fe3378328862b0d143668315079626ea18ac9af04d60c5429f87150c8a26ec363856303c10d161a289f6858b1994162453f84d60c5439e43458a7e0864011811505fa15dc1a28931124a252413583c3070e175c64f875b1d5e1cec07482bd0c8a2ae45568394868b008c1a28a568ba30e0451b4345815a14fc08a82fd04323abc616815106890c56056870b0902148c7b94289815a0efc0dc8f73038e148c18e83150ea20a221adc3bb06b514fe4fb8a2d0d9a06fc697895b1eba0b845134481877e06e438587350da2071c18bc317051110160338e910f9d0f761e4874b1a0a0d5c0ed821501d20b4a1d5c6d90e190ea60a881c686e30e1c1e942cf859e29ba1a2c34518b50d6e384870f0e9e1ce41d4831305110d160238e0a84f709ec1d5433f86ce0b4a16dc30b07650b160fb832685831e4c3a683ce857f0ef42a681590395098e1e083d284bf26ec3038aa684170f2445942098e16072a0c5c70d0e8e0c92055c18b0ada0d6c7a381de80d70bac1ef40539a7e0ca2015c01f0022037a011c053071e008c05585610056014c18281bd076609cc6ec8d2f0bfe0884575836f00d608241a1820b04bd0826182822106de0afc2ff406b9eda056c7c385610f5a0cfc0358ab310bd01ae0b880270bf601ac13140ab80a60e3c0158053060a17fc110836f058a02ac15f83450686082c104824d1b62156412f8b5516d21a745b1425f8d76097a15fc3050cea19ec35586ad0d761a5434986b904be06fc29e81c10a7e067467d873284bf348457d40ab8056014c575811500460c1412f82bf16aa) (ReplayFast.packedGroup 6 0x16cc2d2855d0c850fce29981750d9a123c7ae8f1d0d62300c198821882eb15540e785b30b4a0fcc1f78b1d0d7e15c43678b650c8635340ba46bf891e1b3435f8aff0d891afe36681cf0fce1afc2d985a519d2190c2ae8b9886cb0d940f247e78d9a073c2aa86231b32221458e83ef0b061e7c38587e7105e12d45d147e7900e3e043a187e8891f1b345de85b30b5a13842ac86b50c462f3c01441758036004c58e848f012605d45c887e6891b004c1f983ef0042123424a84ab01b915562aa8c050abe15cc35e87ad177e145a602cc050aaa145c2b98ba8980b16cc0e781bd0b4a190c2ad8d210d7a3dba5e7c2ef0ca52ef62d985ad0ca60bbc35e83e2839f073c5de85550ac23c5467f84b4977f13bc7b64bbd839e302466f487b87860f52253c6cd088d073e2d985ad100e16244428549039e1fc432988770ace15f43cf870b0efe129c2ae84470b2a1b3440f8b0310cd129e13687f1100e004c01080df10de02bc22084730772188c6028866839f162444288070a9219142d985ad07de194c253858319be33145af879f0d7a1b345de870b1a421384433886f0d5a1abc43d83b919b6073c66b44a7910a21dc2b382ed100e15242c1879d0f3e2ef43c1870b10de12c422f8457094e03a409980a5039a0ee45e288668b9b373c1218d9282eb10b42d685a507e2006c1f7855d1a42184c2e68bcf02e913861f983ef07ea138c2708bbe9867054c5564c2b8b5a16941f883ef0c262b22604c6bd1751301e1758dce891f0fcc1f78b1d0aba123a602c2eb0545213e0818eae903322cc6838bf8901b2064427817f1019300e2d9802107c60ecc17c8276980315241dc8e1297ff0fbc2db8cc897fb10b428e4bf587160ed40ab866f1eb20f4a5f8c3c517df367c1e94595837e16525f5c64509450c562b98314902f159c2b488168abf06f42af8d208fff15242a387fe87cb1b341f24be385f6340a5eec6cd1b650e4e17d839307c92f6e0678d22979715cc2884365804a006c1b28e52978f157c7b14bc387de0fd433e8bbf8ab213ca055c30106fa1a240554bbd87e60fbc32080d31a812ea60de85611a412e8e67c846d187d16de1f88cd30b6e10bc6724b9f82a621ea26ac4d510f521b60a9886c97332dc46904ae382a62b8a0e7c46d09aa073a5b2c55316c92e4669c81f9158d15560de85548fcf12a425687e69717121c3214b89850604d25c2c52d03a520660be818310312e0e2b98540970338c441545558aaa2d922dbc42d0b5a1694309458b8b6e16262c58b5f0b12337a5bec2f704060a9a5b4c70b0f3e160a2c4c58d0b1234822dbc5b30b5a16942db888096cb15c4690458b8b1e2dc42c3858b1a411dae2e184350ed6392a57cc59f15f12cb62e38b2c964b17245924b638ae212da5adc4f5022a114205dc05901751dae3b58aea96a7047402c8ed0965b00dc5964233869613d41194b4f88be152c3c743a983da0ea25a3c5c3086a392a5a2ce230e452d0e2f680590f622cfe0888dc71d4e3912596c46d08011eae2fb86a70f5604d2592c2831b852c8e2c585028bf317e43028260962b0ccc7864b119d3613ca05dc5ed0175036e1e283b506020f3c06d875a867f0eb419f4b0f82a60eac5ea4b0381da0a423c3c78709e12bee0be8da706f61e02396c0310b8e100a37bcd15161d001635380050dee1cb2578c0d109212bb6017808295d7016404147238bee1c8a571cf7903912b660be83c90ea12b5e1018aec95ab0f4c568cd9f0b052b067c1888e957f152444c46218c6a188255dc63b0cf21ada1b8c3b506e12ace3668daa955b153c5df48c184ea23020e1c03903852a261de8f8894df0ec40148623054511460388eac81ef2aec228405d80ba03da274c07109d11d061df8740944f0ee45134a6b877e07324e7c743139d289e5fb81cc86ab03ac1aa48b3878a122244ec8b31139288e0758b44907315a47bc4677891620e2208c67718990e8e1d18410943b160c6cf83d681c3007400780e094030c246f549af83de26ba4f5c2a1167e0a8a463c5610d6d027604e83b28993132446344e78612139a4f0c1bf1bc51ca61df872893832cbc0e949b7877207324d7c1f30541261e2a3854514f125de311802892d739ec69d882a92c706f42b083b306621ada4a6c5490a8e15144a643a380a20e8a4adcd010d6d1c5638a8ca49137226c44387431149255e05788f6922f25943a188fc819b033401348c7860e3aaa0a3c19f028d1b962b486e503b922ce45e820b118d19de652811b1835139e33b8dea89c3139c270485f8796283a425c5db081d20e62ed8ad8906f3134618811718351d462b486e503bd1d3655a86c88e3315942bf43a38096013c576439187220e8a38acc31023a306a370c07100e60db232ec0071c9517466828da687bf34bc58183b2855f0abc1558c98874725944b782e111450e461c8896305c6226a1c8c2df05ca22721abc097007e03821aac3cb10d10a462b483c505210c6600a8ad6862b16dc2d686968563156c78a40db879606ec06d425f8e86349441942198b6e169433f41db8ab2368c35940538cde014a0acc17f0f02122206dcd050e961d3c0ed82b106ad026601180990632056410c81bd157e09b41d982ff122e26ec18a82dd14ae0e4436286c30ac61914548825f154e0d541da87150e3203b43a286e101b63cc4550439182b2)) (q (ReplayFast.packedGroup 6 0x23741478a61160629b2409c75b1a0a2b14536480f87162fe23e6c2df0f9920360b886c4851f1b3414745bb9a122ecc2dd480b8d221a3427048079b3e15fa3ffcba5001e36fa06bc56102c6035a0cdc26d03350186136806105da066e1698d2b03360a7a3fec6cb10a21fda360c5730d811e061e2878103bd1fde2b885530d8a05c436347f587720e2c3f8cbf717a919862fd866109c11dd62fb8bb70eea2baa201c03708051fae04b804700011fa633e885d16111f9e1728af31ee505c630086b50c2e05c238fc0550e3d1f8e03a8d648b23185c30184e08aa312f42b284fc895b154425685908cd7172c1f3813503fe19ac31347df824e37e233bc04b0cee105c2ef86b68fb7186404d846680030004685474d80021d32334c0010cd11f6600089c08f37000457247958002256a38dc00116f10f7e00083de83b700040ed470f80022cba367c0010e1d064e00081928d37000455b42678002099a32ec001171919360008af68c27000455a45bb8002193207bc00101ed16b60008b3a8b4b00047c24597800234022cac0011aa1162e0008f5289d3000427445898002379a284c0011bbd13ee0008da282e300040b844e1800216ea013c001004d0c8622483211cde11fc23a8e2c881304f4020840889ab016457644af8ace1be2250c059005e106c5768797055204546c143ff8bd63c221fac5c7007a0a0c75f43f3825a2eaa1f8c3b90a9220e40e643ef870a20620e4c15303910d9600082a30542025c38d4341875a0d02066c0010182033218ac0010192375a0cdc0010bba2cea089c03107fe020a02bc00f1c350096172883280371d94009c3b9172900062c5831510ce004c40380010ac22ea42b185830f3a1e843d48d050e0a1d942ca8f6d0292006a010c3c51059006e1c583d7036a046c0894001802600043ec81bd0ac2165469087db0ae6160c00d87ea8027160c0108013062a15243cf870b1ee600944138a8910922f0c58481490c822ab442a40258f521d9400983b900ae0e2c5fc881e8043004c18a80010fc60ee41c580570fb62fc42c14013973e004c2a48cfd0e161e7c2bf856710ed004e2bc81c5004a004c0b583150002008442c87e302a62c7c28b85731a42157406f8855015e3092072ceb30f3d018613682ed05ad015e2ac859480371c4c45940038aea045a000c58b0b5a00042d286130af2000c5fe851b07e20fbc564857309c1000e435800181221624001800100ae009400983ef0d762ea400d8cb116aa34842ac86ad02d632f426a8c5c80370c5435d801b03360e2c1c1884d0d2a216c28b8559178616546908e03101e05fc59c40018b12000c2168061069600041f8802500360fbc55c86c90ae6067476c80e5033632c46598c1718d61e6c27d85170eee165c268865c83370c541c5838910910396012801b033a307c03d8cbe80c3000c00080250036018460f8cbf1572066c03dc1ab18f1018600080250036018455c819a80c3000c0308001157201ec4068c6b08aa1a6c639407b87e20fd45e540618006306c63881ab1969000e1b2800280af10b408a800107e20fbc6768cc919a63084018805b01061bc466f87b508aa39dc67240038002009400d80031cc2067428486c880070fc41f78003110a12bc22e8245181e1b3a001c377085a045400083f107de01ec122823708ba12ac40b85830f3a1ea4682876501ca000c6678c8518de3334661802f00ae1e52001c42d022a0c5408983f30be2128442b8dd307ae000c03043f3822a000464488df19c1044e18a881f1432219a072c31500020fc460c8c1d103e21dc4378867094202ee2a3829080f70ddc216800107e20fbc60786cf08ba12ac2c1879f0f521c2c3b287df01ca044c05d8c19183a01ec60540bb82260fc460787df00020fbc1f98ccf1896333466182b70b8602ea072c31505ba0bdc09783d71a7a03921f9c3f1181e1f7c000811305b20fcc157884687e700041f78c511892310c6278b431ced044e18a8001003600840748127022634f43ff8d3701ca0a441f947df822a00041f78c931826326464b80310f2b020c37887b51ced1b3e216811504ae11541288137192a321c60d800107e22bb437481110d9e333c7158ca28d9f006c0108e3d0f9d0abe07482ae862b1b3418a436580020d9235fc5770abd16de1758d368b67326c67582b718a50abe1578bae8b1b0e347ae455f8d9a1b1a2aac3bf17a90d962bb83651571123e27786b6891b1f7c1d943158516000436383150d850fce40987f50e86202a0c2c05b03090e4e3ca8d1a8433024c41b41cf924a0eca0bacb691511045e0818d088003000408b8d490002045c0e788850aaa20f41f782190aba123466485b710d5000608b8175039e1af4000858d110a30242ac855d0b061e7c38580e50726201c3a1886d19f90e4e3fb883502a633f210cc5830f3e1c2c403874310dd03963fe88270e862152000c01b002600842ca8d21037a086407280010d9622142c187a90eca219c40f83c5180220cc3fb4219837a1234615886a822f05d40e785b30b4a188c32186bf0b2a045c35e86cb0abe3484442802905ba201c4338c01103d045e0e7811719be2b0c5ff886a822f073c2d985a50d7e190c2ca801b00422dc466f8d21090e2d8c61b84570216308462a81170fe105d624786cd02ea0fcc359839304310fce0e783f30d7f) (ReplayFast.packedGroup 6 0xd4668805d198e0c8c67185c50d8211346758ce7050618540228c531cb21cac3dc862a808b00ec60f803519a201746638045087a01bc094809280bb00ec60f805d18a63374094805d18a600f401d8c1f006a334476786c119c604943cb871d0222042c10fc42518f1049613c82830502339c61a848706ad017666e803b183e017461a803519a201bc22183f280bb017c01d8c1f006a3344789871d022238ac66e803f8d8233aa01dc03519a200bc02e8cc7024a338c2fe8cdd1ace3b3c63c8c53007e046c01d8c348277314c096cecf19b9049602e8cc70b9e016401a8cd10bda10d41fa81250fa2339c154876d19d5017602c803519a2017467185ed025a38ac72c8ceb18a63aa421b8cdc825b00bc39581111ae204b477f8b25085a30d472a8ce680bb00d47268cd0807f0aac01a8cd1007e2c94673812519c6017466e41258bda10d420d81110259017601a813b19a100fe155805916da1c7439281110de238ac10e871f19d617942168cdd08f2108c2818b23090a12c201dc03d05563c4c04a805d0e3900d6033803f007600d460f843119ba331c7728c35050204744e587dd19d500d601d842d007e17dc0338125198e00f42e78cdd006a096c65f821f0e5635c47648b25026a3b6c61a8ce704f233bc2438af91a1d087e10e86a71d8e0aa46298c7900d23a046df4125807e17dc0338dcb1c8233bc63081c30e3a044410f825b1b9100ee01f82dd03ee049460f8cdd08b200ec663844d1dca339c15387f313c900ee01f8125183e337422c8419069e00ec12d8cbe824b00fc2fb8067005e33740928c35095a04745a985c90bde0aa46738eb719d50496017803f1dca331c2e781250dd21c743b4871f1b861f54629827908d2212a092c5f700ce044410e86a70552314c0938097021e396c0388e34807f338c09285f719ba27f401f412599c617dc2168433085e307c66e8cc7006a00fc02280931dfe01a438e8c5302221a9a01fcce3186a04942168433085e307c6638035007e120c04988351e06156c27681d2824b30d42fb8067024a307c09681110f4e106c62982a9024e025c0868071167e31e2096c5c51c6d04962e285f71c6e04440928e5918a500d62fb812d025230d46298281006a1a9c00287ab0e5611a46638d7108a61e5c671403b8466318401d871d0e4a371c3b8872305ce13d42688518846717dc03384090e561ddc10f82330e450d3e668825b18f2173c5b58b6f197e1bec713834f0e562d140038d7109ee13e417387d517123b2441e45ef89aa37742f7484b8fbe049c7c380e2908f1a7465f4479813611e46cb483f8ab606f426285411eda34f423e84ef118d137e209841508fe11d426f45158a82140c2c38514906f003c00581a09053163c22a851a902307042c58a6e8f0f1e1c544480d878a0dc216dc26d05a608b4406858b03820b6a406c26d14de01866c4806090130ee46d047f7875a0c3441b457185be15c23f4c577028915362ac87e887df0ed41f741c98a9a07223f7c1bf1a2919862df8e5e83eb07d433047db8aba2aea3c0c3b908811d86147893e88fb11f43ed46398c722ac2360c4431d150a261dd8288842f07b410b4621976629c2161c1f5058515c61e187608747212c1d142c1876a0b02240c3b50901157e1c188c48aa70e0c58944ad806a3c3a21dc5730d9209d440543e38ae6202c36243e18ae60c7e366880d0abd00961e28024856f2fbc2bf41f98d961fda0f9c6411e5907be2a980110b6a169c36585710d6a12b4321410b80c638ac6758e2519c100ae2a78a26803316d42d7878080231fbc40381f3002207d40df83b28023200c0fc801900220fc440d401183f2006408a802b002207cc0f780a5015e02b4600810b102107e60158862821721644044019803216bc2dc85a70b6a2202015c8070056042c177883a82170bac424402b8d9a00aa084cb4d160e0adc5b3402b9a5e0454428810900560f8c1f081f904aa2b1a06fc37707ad02e61db8620803f0ef42204019900e0062008c011003e0b74433883f108e037a00cc6cb1eca216c42885530b5e004435a87b7063e15c400c801f022a042c2da85af03e607d41d980b90d8e2e445ac8ae7160e194c37a8e0f0d8210ec174882890cf0b7405c485b822a1b2c01548598c820a9242bc3b90a9e072a41cc38f107121562b38da08fe71fcc6148283185921460df8d2e8fe30ee43f847918f2200a241fc863107e1fba426c569144520ee41d884d03e607d41d981ef16960a0c5a8484d805234ba424c1f303ea26bc4bb83b2908f19044d7483f85ca20ea3c0c84f0ca6039a2b6c56d02fe1e02015c011003e0374223802a907b152c22f8ee087a30ef41e8480783e606f46964801900e0f5a3f9c287050a3202360c7f301da200205cc019017234ba16bc6910d81066e13682d7037a0ecc185830d0336030c06a8026907308846c3483785ae16b41694835802a002c06f482f907e077a40bc54f015e289a409c641138d097e1e182df04bd18861e282e3164e288a13ac2750c411ff61e187fc851f0a3c69e480f82fe1d423fec84f14190a3e147899310a215dc75781e50fd63db2147c561102e204c46e80d114ce0a3c53089d7076e1ff43d48765101d1ff63fe8a73104f151c40fc5690b01204e4eb828f14c20b941db83c510260f5240bc7fd14e633fc53385471e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x32fc0198c9b0076322c01a8257195900ee01c8251197d00e60198c9b000a331c0188b6b16de01a4645803b00721cac39780070ef606b40d58c6118f204f43e4872719a233bc39187c70b9615ac2008e4b08be152c2698392807300cc64d8059000a331c01880390ed21dcc6e386f3010606ac08a807118f21f24668872309ea114201cc03900d2322c0198c9b00b20014663803116da1bec3e78c79055201ec3be86f3035a020c6308115009a04f43938cef0b96392c268816f06660144038c0691916314c08d824d19590146038805080f700cc64d8e4506961f3c15486fb18f21c8c3e384f500f6339c75b85b31572069203dc56b000a331c0188b6b16de171c3968401097a2d3a034c033193601640028cc700622dac5b785cf007601a437586e9000e35c40888dc70faa0b9c09a81ff1db6152c189831b19ba01ec7678cd10f9e391439187c704d60d3425e856b08be1e6203dccef0ba609e40028cc70faa11a41738dc7022200cc64d8035195a173c0f683e716d62dbc629806f1c9e339c596827f0c4a30d40978b411ad633442fb87cf0e461b4c15a84bd0eae1962037cc9b19d616cc76a40698066326c02c8005198e00ec0d68c610062020c08a8cdd000a331c2e7845500d207fc76d831119de343c27785aa80d31c943b885310fa900ee002803b198d012e2c78115096d00ce0028cc7048e091460f8cbf006600ee218803999a21f2403d4033807231840028cc70476322c2e78247183e091465f8241195a07c401d8cd100b612b461a80330dd635c40258cdc8067001466380310e3e06ac019404b800a331c11d8c8b0b9e09046568247183e00ec668805b095a30d40188b25026a339c13c84871cce212c675818918a500ee0028cc7048e307c0188245197e0904656823b191600ec3758d71164a3b6c6738045829633ba01dc005198e091c60f8031048232b438f813a8073091c60f8245021500be12c8253195a00d46454005800a00bc7208ce2805f04b4017403398f21fac629402f800a3434677869d000a00bc64584ed1ddd00be65f80051a1a33bc2e0804f006600e464d823d048632b460f802f09da1b5c7a5846919ce2c9414187211ae21eec3d9862d0b32183a01cccbf006a32b412a8c1f00b217b40198005009e2db427686d71e9600e46734033800a2db401d8c9b006a32b412a8c1f0866334466e84ed00661b5c0a0847508fe145201dc243183e10cc022403999ba00cc241847508fe050461a851503fa334438e8b3f027a31e2019c04f09da1b5c0b5848308fe0752002c033197e0014671803b006632fc6308dcb035a307a019c033195a0014671806f006632b40348c61013a322c01c8093183e0164095800d0016012c61a81a719de070c38e872502221bc410e84d506d60aa408a810d18a5069e0498c1f18c22db40d38cdd064231e20a5c6ab19e104ae04e8c8b0072024c60f812b19de177c2758415025b112466e412b98c2070c39286f109aa045466e8449024b3b146784093806609546564039813a322c0198cad0072095460f4039885a00146718215006632b402c843319a2337401c800d0016012c37a8c3501261c74088821d05523b342d9409398c2070c0fe8cef036e339a01cc033195a2db45fd8ce7007209e41438c350f86120c097859f1e062d046ca84e50a0610a201ccbfb19ce00146718c61007208545b687970e3a1c8408887bb043a0aa40928ceb0b66198404984690b3e104a092c6030ca6108c2d0850709bd02760198249195901be2f68069847a326a02ece29193500ce0028ce30066372c677805d1916093c4234051813a0432019c05d191600cc629800518c22db460f802d00d201bc6688051085a3bbc6b98cdd09ca11d428187e280a3326c60f8ce319ba024c028860319d501be60f8cdd000a338c630802d00ba322c0378ce70296047409240518bda016402882ad0fa22d4c2df8c3519ce122c14e87de824b3b9c61a410b835a32fa049c4371c2d01e61688bde80df01443db406980ba322c63081ad046e32fa02ec03318a600146718c61007201740498ce700d21ecc6b88eff0f2e30d413c804b09161f7c66e4069983e338c034806f19a101a601a8c9b19c6182c03c80690c160b447244093983e00d464d8ce3007207dc16e8b251ae21ecc0378cd10c1601e478481a70bce31e46758d6d1ce101e62168e1680df10cc1ff405d806a017464d40699ca233aa019c033191600d464d806f183e046c034406f800a0176671824300b901a60028ce30066322c63080351936069c46f8c790f5e3342022ce2919a100ce6308033005a0112019c033008b307c1278cbf000a011467140338bc601440028ce318c22db408d81ad034e32fc63c82371936396439786f115d63374216843309be33442838c10800b31840028cd10646307c6b480791b7900160498cad00d2314c6308cdd1dca30d401981251dca30d422585f7006a322c5f98d7319ce11a4142800480d33184037807100d231e40d38c1e80df042c645825304a201bc60f410b8216049664d8247183e0914037410b821604b4668410b806a32b42ea8b6d19ba04ac772844b186a042c67381fd0e3a04443e782a9096e04342c3800d09bd042e225812b1af1024e12c8c1f04ae01be65f81ad1c82318202eccbf008b372c01dc69d19dd00d666e803b183e) (q (ReplayFast.packedGroup 6 0x6e408683ed07d20fac07c81f104ce2f8211ec1ad0ace160c3cf878910e206b411e81aa84cf10e428e42598ab20f9c3668f5b09d62f4211ec1530479094e07f8d0884970c3402f42478d1e1b22122c4cb0cc508ce55c84c50aee08ca121c1510712347a120c57503d3012c0f4423f876a2e52088c6b9022108f61f383ed0a8a135a11cc47d118d06ae0d581ac843f07442b0885d118d06ae10f854510f206ac4028573107d08de2b984c500962ae4119c1e90a22144c754421f835620142b0812910ca20141c581c30ace15a40d38814835706ac43e421d87060f0415b41ff8d2a0d4a0fec4cd031e056c75041f98ace129207fc0ff01f6009a0f6c0ff1efd070e1f683eb0afe07b43ce839f073a1d520d5c1c302fe06ac40e41f187ce0fb41f58bd1179a03e20f7c6651a5107b61f683eb056e0e941d380f883b715dc06641c3838606b2095c5590255074e2bb813a83870fa41f6856509fa351c0dbc7a10b05013e2b0867703a2013c1b084170bb6231a0d6c10d110506ae0b98e34834f38d469e8f6d02463aba0c3c1570cde061a0d2c67d1a51066e0de81d303aa3bf4271419383060b020c4c3990abd0046176801081bf0b7406f418789b6148426e417182e203bc07589b082e328940768978829701740f4414181da3dd40ee413d996232dc2178cb2806b00f401a413b8aba04aa09ac2ed1a6d04c679a873715f23dba097c10305b1004600882da825b0044408412b80220c7a094c01107c1049e00883e2824b004421d412380221faa08ec0110b21046e008880a822300440b8410d802207e2085c0110335033600885ba813b00441b2409780220c5204ac011019900060088000812700443a6407b802219a203cc0110fb101ce008879480e3004432f406f8022076a034c0110e1d019e00886ce80c700440c9405f80221a6a02ec01104cd01660088612809700442d240458022165a021c0110b2900fe008858a807700442744039802213ea01bc01109c1009e0088026806b0b9c2e78ec280331a2c35940118022212441d401180220bec00885b50b5e169c2dc8035110200647a181ee8033218c008880307720bc42d385b90b5e16d401a888110e6218c00882dd108a0f0c1ea875b1a0a369440d86cb003100d6439886305ba201c01b8845078600d201bc2f1002100d6401854907722152019c20717d900be2ae86b6800f083438d4005805e338c0028cc7000e10d460f8cdd085e334421686c114163a62003ccdd000e32b401b8c1f005e338c01c803f0ed21dcc08886dd19e200cc65f823d07b6326c2508249191500ce01b8c1f006a33440178ce30bd600fc3b48dc7176e13d4019803b0952145c0d6869d18c213bc677403f805e338c01b8c1f000a331c018882b08d200ee01b8c1f006a334402d8005198e00c401c8083022a00fc25a4039805e338c01a8cd10bd600144108cc6806b10fc019400799ba00d464d8037183e0014663803100761ed4378871f18a601cc0178ce30f66001c41584691ae207c45b68039165a2e2461a8c8b012e049c6f48049021a099c6f782cb0766050c09f8b8503c900e66738035193600dc60f8005198e00c401d87b50de21c7c629802f19c61ecc003882b168e1ec46e3803316d62dbc03c8ceb0bce00e42a5803100b6166c5db8083093a126425e811d1dc100ee0178ce3000a331c01985c30c1e17ac668843f19b900d60198cdd006a00e621f8cd0806b00dc60f8059005e338c2f68005198e00c401a87b10f6a2d0c0888dc70de231e472c8bb701062d6c6294035806a322c01b8c1f005e338c66e883119ce00e408e811b186a314c024829d090e1f7a01cc02f19c600dc60f8005198e00c466e8cf10b1e1dac3ba84d109ea145a01bc03308ae3372019ccdd005e338c0198c1f000a331c01b8007168e1344678858f0a3900de67887b30dd60014663802f19c6170c30785eb0bce33446758005198e00cc60f80311d52314c02a808300963372019c033193600dc6688039195a00bc67185eb000a331c11c8c8b07ea339c1218cbf0d3a011201cc033047e326a01bc05d006700cc6458005198e00bc67185c316d62dbc01c8ce704961774656803b19a22f94675861719ba010c6298037186a0a745c540378b86396403385ed0e5e1dec20e872b000e363c24d849f055600dc04a8119080620ac1d487d30a9612f40c3878e808733740948124807f163c678403b8066322c1258cad007e00ec629403f800a331c0178ce30b86017c66e87d1007d00ee0198c8b049632b40178ce3000a331c2e18ea919d61f44031821e807300cc6458043005e338c2f68005198e170c30787b30f62001c0888b2d186a092c6568e591d96314a019c02f19c617b40028cc71d1e00cc6688005198e00f40178ce3000e35c4415879708d209e401c87b1022200ec6738af919ba08543608e1718a6017c037403b805e338c0028cc70b8600f46b881ff0f2e001c173882b006a32b42f681ed00fe0f9c313846d0cd6337425f83030cb204c437f812311d100e60178ce30bda001473d8cc6806700d46568005198e00f40178ce30b86095465f80330eee1df46b8873103fe0df47224033806a32b4019813119b900ce39184f5005e338c01a8cad000a331c12a8cbf0bda37540178ce31c8a398c1a587ff18f100be01c8c1f006600bc64d40398072) (ReplayFast.packedGroup 6 0x1d941eb8377070207fc3b042bf87c2013c4a68b0312120f84027894d07b200840df87a90eca0afc1368a9b009e3abc14282dd0c120f544f541218f521d943d186fd07ae04841bb80a516fd0afe010804f01860f5c1bb82bf13c20d4c14d42bf87021d8214ecd290cf619d421240c385c6249a039c55d00e5014e31c811a804300844738417009e0084029856701860a741c3879f0e160afc47843878ace15ec478429d876a2afc44b83870af60adc3cf83a10e8a0df2061c02111a9014e44a88ef11a20afc385875d1d3e014c1b840218186144c14e8021009e107c257804f0042252a20fca8106ca250a14ec02114850766171887a8043030c027829d0042107c2898549056a076421dc3651355107e2a482b5077226041ec879f0e16144c5ea8982804300841da838715a2107a212c05f0249107e5fc8908804324b401088f8853b0a7420bc51301850a7620b8549053a0f643cf870b1512105c2a4829d07b21e7c38587a90eca0ee40098f8317aa28ca14ec0c30a26107c20b8f83053a29a41b2cb69057d0a761c383b90a920f041b283010026205c513875b0eba1d8c54a80a50e8a1d643208d290b02199414e441f882e030c28983b9149a160c3cf870b17a9105e061851307c2105c027895d0a8a0f643d48765047e3e0c3b04417809e24ca1f0c04f12b107761e083d08187013c0ee8abf0186233444888e303b3159c37640c3809e077455f83e10ad20f142c087a90eca0dc455f85690b021ea43b2829101d20f140ec888d11a2107c60080f501860b7445d826d18450f8602781dd07c205d402781dd07c2227c2c187a90eca004c7c188ca87c32afc4468887112a0ed41c38567056e0f0456041dd882e131402783e1084a15a40ee85490b021e7c38587e5084a15a40278579082e13141f081dd0a9216043cf870b147a20b41cb8441039a28ec05286411a5213ac7b841dd8ad215e44a180ed105a160c1e583c90f3a247c49a8d050ae62e3c34a81dd096e19440b98c4d1c2e14421f0c04f084a0f1421b8583105a1ea41f0892c884b013c2128439921205d44c444378a920ad221ac54512b910a62a48545128903ae0758a10884b15e425b84248847142c21144259f06104a20fc3710026223220bc5790a39102601c86b6880b070442943e787ce031c01341eb83d6225c0a888d2866f15a42b388a683ab09c415140c391ae232c40688a0809f013c0de8573098a156c2a08cff0f7a075477e8b8f082d01e646d88d7117a228407a8290809f06f42bc8cff096a147420485611eda013c03c86950d1a1a441ea8073083e231a03cc5730ac234f406180790842282c2b08d3d018601e42028f6d037a109472486f7066e231a212c20101121172204ccff0ae606f414a85610811107e20f8b72881310241f1442395723aa40f1441b8d920ecc3028dcc882f15e41f683950a2612e465a441387da0e5465a44098c6e3bcc46344059eda056c7c38d3d037a09b468a8337118e2f6431e84038cba03da200c4b507ff043c0b88c4c87eb187404f846687db0e2c1c183ec87e70b8c4bc41918332064401343f18ad226821f6c389145d0fae1c78ed887d30c141ba43e7804e162474b43e3803a133478b43e18eca0dc206ac0c301a90dae5d9858886c315d468481e5031e0172190c16f00da3cdc1b0857902de111c25a832086c305bc2bc86290ab2145a1a4c3411e760d22146c2031a460a9c3558b0c851701b42b0816f0d6a1eb40ea8f6d037a0a2c20f828d1ebd05be366806c8017005c005816e864323cc190810f18ad073e23b84b480d7158436681bd04da01ac1d98019027e073a1acc01d027e3bda0e7c1bd039d0d3e1c58af317ad014e1d0805280db0434036414382860b4a18bc0e3069e30da155c735076a0f0c13583170809035606a802683cf0ee41da892e80db2aac54788f300da0d84142411982ae06c203ac66f02ae1362036caab11e60dac0368075151e257c2a4811880eb0d640df85771c6a2a940f3895f0ace0c4c2a486ed14a901b6479836b06b209b40de83b303e2158416e8f6d1a7a3e1c09f80c301ee009c088822300da001425a82d3192a306c1558075010231c43d28cca86d70dac55543db8f0a0f5631e8637006d0ea617a8c6a8727384462e437d8cde055c303436b850a2a3a1b0c36113e90d96180837d00a504664af89b902320fc21b0c2e5151d0d6651582e3151d0d5e2b38aa486a71b8456f4217842e0d62160c56905810c86190897501de26b21a7c34f016202bc48a434f93d202b44a7434d8ade0b2a0d5c1ab0b39085e0d58216866706ac313432783561b6a004c1ab00110c8e0d586d4864303ac0768a20863f21045dd8aee863702941fb8470862b0b9414243139616345c0d0421d8ace0872181c0cd0a2d0b6e3cf870b05b50b9e203851a85b72954544895e85970dfc57042c18ace26b215ac3f11802046608c8290855b24ec3f28a3485573db40918d3c853b14a4293874f0e660c9a0e1c6230d56070a142c38b1439050e0a1826685071b3445a428187160ada133c077034109663008adb0dee0c142d441f184da0ba440941c3868e07dc5cb41ad88c6119408d8236835707c40d581ad0a9221d42b3838b038507c60f88864847b006c3d441f1835606b42a481b907da0fac0f882590256158c07c41f1847a1b340d581ad0a92))) (q (q (ReplayFast.packedGroup 6 0x254c4a683d1149507562c18953047a299a0d7ce430d1a1a4407381bf017e18a41ea86b1041a156430f8ef316e60cd4152412786a2151c2b385810f3a1e0c0f487a90eca1e7c38581a70152049c0d781d5123a242c1db8b9483ab1d0c00989bc835f049c2a385670152069c0c2c3c3050a0e2c16f82b707722462093c5470ace16043ce878303d21ea43b2879f0e16069c0548127030a0fb40d783b90fca098c4fc41af923a08fc48d4185822a151c2b385810f3a1e0c0f487a90eca1e84382879f0efe1c2c2bc8185124e004c5eb8a08824f02a40d385670a8e16043d487650f3a117c1e18371024d061626281bf0ab22e0c314827908be15d4584867d0c46186431e81d50a2611bc08d826f09620fdc55c8233048a0ecc279864502e62c540a484a3035e321c2188184824f0f0c1c58127056e0ee44994127878602fc2ba81bf050a0e2c16e82b7073e0e743aa84bb16fa348c30d863d04de075409340bf819602fc03d41e98aea2e3c14d864506e502a60d380a914fd02d62ba81bf016902a60548a1682ef19ec35840a9950e151c2ba81bf0ace16043cf870b12961be43a18a4313c602a405ac1970d2a278418283e904e2106a054c5470ace16043cf870b0e86278c37c8a430f421b7c382879d0e9629841e3838303d219143238ab90d021a44346869f0d460f542e08b091516054c5718bd50cce06c405a80a9073205dc10b41e98ace151c2c0879d0f062d2410d40c9876e1f3205ec57503fa094c06480bd01fe07a2129c57503fa0d84129437381d2086a1b0c16103a10d461a8802111ce2324142435180420d841a882e1942e0b844f14361866e0d462bc82fd17a50d263a188ac809f15e425a82fd009e2324652404f8af212d417e804f194a0cde41282e513850b4603481d08427084c026804903a104162b98b8f0d2a0412164c2eb1a050afe0cb869504650ad646e8ad91155008600380211be50a764458151117508de10c865280333dbc2b0801907a9086e2b38f30843309c4590420d95b63da20fdc5730d721442085c2eb180e08b408541d58d5e18dc78b410585a20dca075c2eb0b9a104206cc30907a90196724806481ab15cc5c740c39be2035203bc5830736047a032c1d50ca500ce101834880431b34003400f803a003c3368240803f29dc51e801f128500363828630800f001c2238105000f001c00680210af20a7458480790a2612e45af40078ae60034154802109ea15e414e84b5000e10b45af807919ae00cc32e806480a31de43df864a800f15e400384b70ae6003401080c316be331403c80330cba1b2469a850b19aa332c2178a74801b001c00688e6809f043c03b8c4c801b15e42b98021009e131433e8b090ab234a431b851309722d7c2a0846708fa003400a809f0431013e2bc8007004213d402784690c8234a433d8051021e01dc02980050a3a31342168457087e112422a8c0b18963124627805b0bea031e0188b80809f001c010804f0b061e743cf8d050e160afc063884d1426247c6198a0e818f266447e8c33132901de03b80eb132d01de07680ef12dd001e00387cb00ee001c0108b7101b20ad432e826d04f216f4107863f0542346415280c7191a10b45b8831109ea0b1c1ef8c9d0842334c39187771ae207ea06cc105000f01dc010829d0af2008403b84b516be001c03cc5730c6e18f432e811b0d91001e00380d9066e013c55f802100ee16043d487650f3e1c2c2bc84b50ae60aa427a8b0919ae1474216807900cb1b2466c850f0a1631c466580650be210743bc87bf084d01e61368b5f1536378c02f86b9041e01e400240d9804201dc1b0820d04da06fc54d8e351d5e143c55c805f059218f4150407984da0a9415080a505ba0b1c4db83d7192a0d44447407780f2111c02780070af2008403c864116120afc0878d290cf6014c33a85730aba147411b8305171e0e1c284846316e61014582853d01b20f9c10d80770a210e1e182838f06dd08de55f83370afe1e746828236857f06fc15f42b58af2175a03cc1050af2013c0108007157e15cc15a84c516121564289863709722d7c2c185410f3a1ea4682876508ce09bc04f8de31d5e01e419b8da70026221a15ac04f0042001c2bc84b516be160c3ce8d05057e0e2c65a838f046f0cdc55f823700f2369c15a42bf8ae63abc71a8b3d15ba19b43c98505013e05ac2a086af0d5a2b5a15ac8a90fea221a028c57300a23aba11bc3c1078622f2090ce1d1b6104162bc8ad28187103c2ef83a280a71ae40294007800e00840d280070042030c33e8b090c6e18f42b9811b0d92091402f40c38af210042ba81bf000e13140108eaf1612156431b863d0f26150408d809f046d001e0828021053a001c0618549056a160c3cf870b0f0233f40a989a2820b030c2a482b5000e0fcc1dc8ad103b20d3c4b9400781860afc2a483d90f3e1c2c67e89b7014a0e1c010814904da06fc7578d1501d2041c0828007053e0b74164812101cd0e1e06183b90a920afc1ec87a90eca07647c18b9514190d4e1c08a6c80a306fc71a8bb306a6014215fcf8301860ee415f8b9514d90afe061875d0e160afa1a9c3351be90afe1dc8bd51545030e02783e1018625742a28b031211030e15f8021018609b40df8eaf1a2a2c2c083810500ba001c06c885881870f842b38021009e030c4ae857b0f52) (ReplayFast.packedGroup 6 0x1e743c181f91e6201dc2f88051176d098e1c183bb0602055c29f421b91121f9445741df804a15d408b800683bb176c30c864283331e7c198409787820752030c561037a15cc34a80d51bc6193c13982cd07c60fa40cc809705a10096030802503ba077c010896d062a267a0efc02500c200842c1879f0e16109c1f041dd804a0184455402580c200840ee81df0a8e15a42c087a90eca1e743c182a301aa191410d89f1004a2a1a0efc06103bd086e076821a83bb151c030802103be15a445c81dd11cd077e2b485470b02008455982a283bb0f140ef40a1911e02c4486406180c20b1c3d487650736028403081dd1e6a0a3c1bf8263076e25b2050c0a100c20b1a050c39b0f521d943ce806103ba06f42a380070ac20fcc1db838b13620f5c1e9856708be0b741d283a70eaa15cc06a84bb0a82193c1fa84670142308a1f9cf3512d90e6e0308443133d002600486e8841f058c0ae80fd0202009a030c5470ad215fc0ee80610ad21e746828da7051d0186413800703ba083c3ce8d050b0a05cc0de8061060a0ecc34a80d5059a0fa2030c00703ba1e741078569078a34140f080e900c21ea43b283710a8e077c4e6433f84423a4c6114061837a09b40678060841f07742218569066e001c2b081bd041e0c146ec83b304e6119c34a80d5059a38b41f4420f841e3cd408a803d8f421b7c382879f0f121d1454589e3007a290a107c579000e1e743c185610ad206f42628a8708be15cc34a80d51706191432783f508ce128c050851308320ecc7b582f1067d05ee1da82ca807b0e240ab803d02f606c20eec44303ba083c1cd83f907e61c2c3ae890907f7267c009899287e70cdc2b383f2873715a419b85690545083e0ee820f07f50b1e1cd8336841f001c0ee84430ad21a5406a864f0ca20cdc3ce84031a0a0c14022820f129616140b983e9058e0b341d985330f21083e2b483370f521d943cf870b0f3a34143a1820f13c5100e3d487650806252c1e283711265100e3d487650f3e1c2c3ce8d050a8e094c107c04f0b0907762218547000e1134107807907da100c19b8567054a26044c781dd1201100e3cf87a90e161d941b0840311f208fc47d440387721f94131897a841f151c2b4807908a615fa03cc2ed04da2c2c03c8533005229bc31180cb05421adc07b820f0cea017a03cc2ed04da01e469582a10196083c20144538ad21e746828da70f521d94530880d1471114613683950676188c0148078889b001c176826d01aa19440088101025a34546c4830b0421112e1798f5485471e743cf8d050e16369c1514443800e0bcc7af443d8c8a086a217c38d1b25109e2b081288847150c09444218df223fa20fc9fb0fca248220bc417186d10766ff81d0882f02c44ab44118f3a19143c1821a881f280c544892688032604544890087f7160c1fcc79f0e160f821f9c9690e862402151c7610e86275a108c03f07aa0a8c15382710b12084401b43e791321d0c45c43e192da1d0c48443498692222a1e3c0af0162244a1d1ca5102ea2562198c567066d0836366847a800f001c2b986cd0d8a1a3409485330d8e1804095820d1c92168430f86b10cfe0ecc1988f5c81cb06a4072406b80d607421bec38b06f90cde2a3858085c30b8408a8336870f14342114243877a090a1b3c3670cad0c860108320865b364c13682eb14de0cb206dc37901b50cae1e2882e85670e0c39c423787821ff20efc3b7050106d62b3818787720a020c2c38b078605862a483b9056d056e4cf8ad9051d049e2a38545153902a615986d0809f0ee467e81a917f100f61dd83890cde055c0c3869f0d4a0cac0da803d07f60fe42f48eec800f02a40938161009e0f140ea8583076e0ed41dc879d137e27ec4908d05000e033c29581d102b62812093c0a902c2049c0c289ec824f058402780a9024e0f142b9800714ce2e3c34a81d5076a08dc52541278ad23dd46d340a98152058402785690a8e16043ce8d050a5615cc5068b8f0d2a0f142b485470b021ea43b283710f3a34140ef817314060fa476c81d50c0a0ee43298e49124e187c4b140a982c2013c2b485470b021ea43b280b5078a0dc43ce8d050a56077c0b980a913ae1a541f589cc8153013c0b08547052203d41e285690b021ea43b283710f3a34142958007024e033c0e88a6d02b62942027c0a9135202a44bc80a9070e0084027438782c202a41c3839d830a25b21c3c1610ae602a41c38b8f0d2a0e6c1e185470b021ea43b28371046e26221c3c3870737159c4d843878786151c2c087a90eca0dc43ce828505ba26c44c9845f03aa004c1cf839d12121d540de856109762e0c1b98bdb13110dce137827108cd058650b80a902c229dc4ca83519eea36920b0c0a90a8e0d420adc1bd0d2a15cc5c783051bc605840ad86f70b1218140cc83e886a30a941a8858086c323f43f2897c86a31e746828350846f0bdc11b4351933e0cd66d28a86846f0e3c1018d87045208da152c5670ad2265a129c7430fca271211ec9cf1269085e1dc81d483fb151c0f4c567050107561c58ad4830b0b7c14240b587860b7c41940a9816a069c0548a2507860e2c2c189590f520ee4557412787860e2c15b83b912b102d60938567034e02a405a8a1f030a075415f894c816b07a4490838b0a920ee40ba82b713f60f0405a8a0483d30f0c0ea82bf016a)) (q (ReplayFast.packedGroup 6 0xb6a028c40115b224e200cc01900a2033c2a3800300fe235c56c88a3037e15dc71a8bb301370c641898adc80ff0bdc0ee81bf000601fc13681030136078a03fc00303ba15dc2a38b1b151e15942bf87a10e0a080c12e8e35043a0ddc0d981b100fe052418f820103ea086402280d91e4d07d62bb8201157235bc2d485a303ea0d1a12ec18314c1036606c8346843b2e4c12e41dd800607741368b0b05da080c6918bed0196188c31e80f7005219720eec33703b9076e00181c98af22c02067c2c900062f8c0e481bf0d9a1afc12c8e4280c70cc455240518032151c0018063043a0a742b2857f0f421c1406788d7119a060c56c80511146076c47240cf8a8e033c5308ad9133d0a7610e88f303ba033e0678e35056220dc20e41dd8a8e077210ec547068215942bf879f0e1608720fcc06d11221e1c4664063978a018a0e4c5470569018e00c8547000615e403185650afe1e7468281c91e6a0a0c366819f113a12d401281f918fd08c62bb83028393000c03185470af208340e4857705f1072614e83771eb9059647d87e512f5018e10688f280330064031842f11ce01ae68b82ed025a04040084063803201ac03188e7019e0594033c0031d69018e0358019060a151c0018a8f0aca15fc3ce879f0e161e240338891117e054c01288e5114627841018e3504de018c0b38b8680cf151c2b2857f0f3e1e24385879d00ce2784101826f03922a2c0a9894a832b0c141c7819483930c1433e82eb068d019e2a385650afe1e7c3c4870b0f3a000c0e4815306c219f4584863d0c6e019c75d8037071e3d3c6c38ed90462380a1b0c999004a284a19bc547142e00944cf42eb82ce057c03180ff03c5072648f802511f9065679c80450d2608a46c3406b8b1a00660e4819500323cd4473401988960a0c17581bd04da01ac36680190ca20b520cac1c90a8e000c19b83410aca15fc3cf870b0776151c2b2857f0f3e1c2c3ce8d05032a03a408187ed06c1065613c819483331c2c0cc8a82866f2f140e443338616345216dc2db066d072600181c91e82239c2bc80cf1262145a0e4c54700060ccc1bf85650afe1e7c38581c9073e0eee44887e511990e7e2bb857905f304ac28b421d873e290a0e4c2f90776290a0a9c1b9097a2f540e4815304390eee2a385650afe1e7c385839f9512252a004c00901050e6e337851e86ff23cc17c8341928e05d451f42f985f23d52199c34106650a762b2857f0f421c143cf870b053a221c3f2889e853b009414e835a868310e42a385650afe00943cf870b081d0cce19982c1066d0cce3ce879f1a0a1c2c199898515122412199c5690a8e025c6d2831b92aa1f9452743178782157a0ebc55b03ae0c6c27942278e96157a034c0cf05ee0e3c1018d23068209bc0348085044e3d42168c7430e161e7c19b42c79b66145a151c3890c5e0d6a10ec4d7073e11aa0fcc183114107a6479816f06420c5a0eec99b15b229720cac01113c5026e4a88312812f27fc37c8922809f3e1c6ff8f6c804b0f2c40740078ace0fc2001c097004a000c0108007050a160c3d48765009e2e541db89ec809f236417289d0800f000c010804f037a001c2b08d3d0d520384139809b1bc60a5408fc4c51705000e0038003023d063e1e083c51319047e04b804f004a3cd44f683b703aa0f144d44097823e009453f404f831e013c01280971126008418a8910812f00940278021031e077407281951f0615241c581e90fce025c4e841e991b208744754195804222944b38f7d1341063e08f804f0042009447089d912823df453b40e5877215242b483c50afe0adc0728750809f00940fc8007004a047c02781030536063c0ca81dd153208dc0f441dd876e0ee448841958b2605cc14d8575037e27644a08a59077e15241c18b0f14f213142ac854116d215644ec83bf0fca072c51d81490cfa2c240ee84f2831f001c012804f0206164c0ca818f04da0bb401f8d23023105ee11b83d2809f001c012811f009e05ec4d4811f004a15a4151881f0a92250449b8911078a0edc16542a38f3a34146d38a6682f7001c012811f009e09b4176807908a20fb45aa83b305fe26a42b482a30a92250449b892b078a05ea151c81f0f3a1e7c1ee870b126e1f94518404f9352013c0fcc54912a5013e40f879d0f3e1ea4682870b0eca07e42c2804f12a507e634a89410fca20e451d41df8a922b6208fc007023e009400180211532159c21381de823f009408f89a883bf254c4768f7b13d9047e0128569084616043ce8d051b4e2acc533411992a605d452540a191fe1f944bf4077884225fa028c37b0231009602881a7004901462bc802503be008402884b50aea038c7578c3103ca3e0c0748077076e02dc0ea83c1014101de2c1879d0f52143c3c187650d9210f403b405183be00942a38007055213d47c181f905060a8c14782c703c603a447380b1150e159c19b879d0f3e1e8c3c1877f0dfa3cc4239811f0c2a0142163c54702e6239c0588a870ace0cdc3cf87a10efe1c1436f84730c46231c430866507062ee434f86a50d0e1a1419942a3850600844f14051810201420fcc579004a077c25a802101c607e40748c31015e02c405b8895058e2242057c547015e243c48982a307b102be05788b711620b1e2c182a388221afa0fcceaf004901de489801313a5014622f85670b06) (ReplayFast.packedGroup 6 0x22aa067c45f1eda052410781b105b213dc5f540699a0a22cc4b640638006002400c80490a8e15942bf879d0f521d943a581c500c6007c3b040638012006414282dd037a15e4031826d1a2a3cd468b830b096a34f414a8cdf019e0b52031c5470aca15fc3ce8d0511660a144bc85650afe1e7468288b30f521d943a581c507860b8c140837111560e644c4855f00d21d82024c547058201241c5857f0f521d944fa83b717f226e2024c3cd1e6a01b200cc049003200242a3800312be15942bf87a90eca24641db8b9500c61d842a385650afe1e7c3d48765123202d41db89270aee06fc385895905020a1422f83a5074e0b74172875307ce12ec25e82210206257409782d30ab2193c1398f1680c7257c2a385650afe1e7468288b307f1012600480190006018c2b284f10f3e1c2c42b814917ae151c3f287430efe0ee40dc89f113e62734140845f1b662c241d38f1f0091018e4fa87430e161e7c03140978286078a035c2a1058a1ada024c5590c461aac0a6846e803f0f040c48b948033000c0048019003e151c2b2857f0f521d943cf87890e161e743a5806b037e012404b89270fde345c17f83170ec1025e0df83b90f02054c42b8b950292025c0aa8d1711b9025e5148a0d0cfa0c1410183468093151c2b2857f0f3e1e24385840f012e24cc1cd895d0ab206fc68a85470afe025c3d48765126608fc3b0830b04da36241b883a7074a15dc1d1845f050a0b7430480f9097615041ea8d2b05423bf402480f6812f1ea43b2879f0e160ee43c087e5172a23540798a3880d700642a385650afe1e7468288b30f521d943cf870b079a25e421c89090f020fec03588aa803f151c2b2857f0f3a34144598097037e151c2b2857f0f521d941e1837101c6151c2b2857f07861e743a5801f03aa0e642af81310ec1007e1e1801e81c724cc52883b903f9025e1e18217121100662a3809701d6038c00c4155837e09b458582ed0206345c0f1826705a504c61828b730329038e0df83cd00da28ac0718d17046d03ae1e180e3954a06d44af4097879a01b407183c307820f1407585830f3e1c2c18d82ad0ace025c079c103002103ae16089850df22412071c1e703a902be1e18370803f151c2b281868033257c07289b8801300240d380188013002408a801f003215e40718eaf01d212d461880b1015d026e2bb8b32803f151c0048115064215942be879d0f3e03ac2bc80190f061c2c25a81a70aee06fc08a80030af238d45d98b6116ba145c2ac801f0136104a00fc1151d5e03a471a8577037e000c079801f1a2e03b60768adc81e7045419085650aee06fc2a3845f1e6203e432284bb157215041b48373076503b61378de3063103ae00c857700ff04ac03340198012045400c80c3133e151c2b2857d0f3a34141a28a868033151c08a80c30aca15f43ce8d05000615e400c86cd022a12d403f80eb17d21eb47b785d90c86186c30b83b30d8636342d48c6306be06a467b40eb8d9a045425a807f17d231fc3d68f6f033e1764321861b0c2e0ecc1b486c28187000c14581e880ff04540718417186e0d141e34019803204540018579096a337c28b89310186033c03f82230b6d033e2ad86bd033501fe08a83fe8033006408a8579096a01fc62680eb02e101fe3b3810f1bde0cb200cc1150a8e0c842b2857d0f3e1c2c3ce8d050872203c3f6839701da11044ac40098032000c004807f019e03cc0e485470aca15fc3cf870b0262278a0a6c3f709e503ce4ef81a7128e06643a140cf8a8e01fc067815b001201fc06780f3133e151c2b2857f0f3a052c0dd880f074e15942a38a8b097a1d5422f8a8682970c141c787d681e7000c03f8a8e819f01fc00480190a8e000c06785650afe1e743cf8d050e161e2448b880f04160e5c11e80f302631d0c4a540f3921e054c0e589dd01e3052433e80d9871e3d3a067c9471336277c2b482d080ff002401ec6cd1b66019a004c009034e00f2028c14902c605740d88173029500f600c800900a201fc4cf8a430a8e203c1d385650afe1e7468287ed02fe06ec3d086df0e0a1e7c3bf8861007a2a1c268845f01e603c41c480f906b606cc25d84c3029205540eb81d1064e199405287730d4a2d1c6d7407f800600640048a8f00a3000c2bc8231037a000c2bc802d11e615843668f6f1eb6176410984b515f2190c64385b10c36185c1d986c30e7a1a5c63f8d8d1c0e05fc6318cf7063a227a016c1bd0d9a3dbc7b68d3d1e3a3d740988e491d7a1b0c1d98e071ead002600c85470006002447980e303f215942bf879d0f3e1c2c3c4821b0e861b340168577025605b40f58897166e309c59a84bd08d6135a016c547000623cc2b2857f0f3e1c2c44d80251ebe0bbc1a440098032151c0018009005a000c2bb8bb31c6a3abc0df86bf1eba0b3c24640098032151c0018009005b2a3c2b2857f0f3e1c2c129894a80130064001807f0a8e15942bf80cf01b21e8436f879f0e8a1c2c49382f307ca0ddc0ee8051001223dc0b288f904c60acc48186650ab23d6a004c5650afe1e84382879d1a0a15e40bf8ad90fda0d6c0d987fb125203cc078802d0a360534216800883bb01fc2b285470afe1b3406780d9124e0bcc1f2879d1a0a24242bc87ed01d236a4327865100de145a06cc547004a2422067c5470aca15fc3cf870b0e861f944e6407f8582)))) (q (q (ReplayFast.packedGroup 6 0x2aa415f8aab0ebe1b7c382875b0e7606e42bb834b04d60f0c1db887f14ae054409280e3154e04d405980a702e606040bc82ff03c60384191832701d21a043958e0d05723864323864903561a820b1c9f7145a03ac1e185f3162e28b20a7c1b9029d056e2ae867d02ce103458841558aa6157c0a482ff0385054e2ae8577037e378c57e85411c6a065c0c684cf161209a414983050eba1cd427181c2829f05441808134825719ec09540938aee18d431d80e70126390c02f86ab1d75053631a827682971cfc12341438922124c2068465004d04963858a6b038e148c155407380e618d431d8425023619d412240738aba1adc46080730cf6194409241358e8a1c2c0e581c7064a0ca4291828704fa0a22095c67501f2017c6c38275045e0112017c7db0aba193c328811100be01bc01c84c71bd61af401784f3075e10aa07cc55d022209d402c40f182220b62073c6350c76016205bc38b0ad9020e2558e890a2101861d982cd06e9006e00d8a73078227dc03089bb079a2ba40d3872912c1006e03083cd13ee26ec1db838b034e25842a780830e86040c38681e30e0a05cc00d8b0f0362295c0788aa880c301841e289f714e60edc1a68aa680c302dc1e2846913ee2a9c52b83b707160f4c4f787290eb62aac4b08d0500c2369451640b7879a0c440738395076a0e141e281bb0256153c0a887e516ae1c2468280f9016e29ca096c1110d8904ae07383b5070a0f141e9875b1a0a1d845958aa681f3354c6d389d481cf039c1c280f90d2a049e1e283b507a61d6c6828aa70ade0cac0f0817301d20bc419f41198ac2351410940f987de2aaa079c54f07a1039e51680e701d70b7c4fb40e7878a2c64075406b8e8a1b44134806a816f153c05b8a6b0e1a1d1c371837906020c9413d874080230bb41368011020204b41998d89042208bc3288134815302a467940ab85ee02aa066c11b048902ae0ca830504e23cf2041ca2d04be2a4203fc0e71c8606fc5e0865d035e0962034c2ed1a55018e0cf806280cf0dec00dc0690fc9001e01681db0012254c03f802d000e000c00d803d0012019c71a857717660684757806d0aca06fc27887a90eca004c4708f7b13b20c4c336407f803615dc01e800900ce2ecc71a800300da15940df802d000e296449b88d9077213c47bd87a913a21d9418981d91409019e03f8067022a00b418880090106254a050c5210dcd020e0c1856509e21e743d0878d0e0a1b7c34483830566346c2a985010d4613fc0d9814f00b6170421984c1010619c43e086ee80ff019c00d803d000e002452c8937077213c43d4876500ef0e2c0bd4067807a001c004800300ed006e01e80070012000c03f80670142006c06788fe803715242788ad90f52006c4ca40a194b224dc072898c80ff04ac4a7403d807a00b203bca63129e29ec1c183c102860582016c003005a046414581c5000e002403b80ab07da15dc3b081830ac215940de86890b061e743d0878d0e0a1b7c27f81b1056612ec0a486650a8208e40e8407785160a0c366819f014100b601681a70aee001c004800300fe0fb403b8565019a28c44958a3b07820582066c56501f20c0406683c1047e089c3ad40cd8df2250203bc14d129d00b603b802d01570024003800307da033403380ab146225fc067c0f30a422b62055c0ab031e0fbc1b8898d0eb60c0411340ab932a02ac52c40cd94c626945248a7b02fa15a41da832a80ef001c001800900ed02860338c7a80ef02842b28077019e033457d80f98df224da067ca3103be24aa066c151015624da050c153129d019e0c1817f1319001e003857701420334033400782aa001c05081bd0012000c0a589a9153e033c68b80f90a8a261c4f383b713dd03e60bf8569037615fc40786e50f3a0e9c1e2878d14f212f42a880f9093629da067c0cf1a0a1e74093871882ab1634003c009000e26a2070c6c905760dd2003c0070b05033e459885f0911001e00180090142001c54f879d1a0a22cc51d87a10e0a0a8a003c0a1001215e401684b51352030c2c1879d1a0a1b340bf848918fe0f2c06187ed01d205fc2b08f5b0d9a1ad42ec8009000e000c2bc8d8d03a2055406780e1168206720aaca1b0282230a050c0090006028408c8953153e13c43cf870b02aa2f5c4f08305037e2a741c780f682ab29fc4f086cd0d7e0e34721861f0d26016402281770bba2c3208cc0090231053652486f90287159c54b40a1801202842c689530012000c095814d09e1028600489530012000c2a480a102561c643ce879f1a0a1c2c3f28142825729ec07289a48143152400480030d9a054c38c879d0f3e341438580a10fca203c01287ed072e107c0748bd5148e29140958559068a14e47ad86b5119e19cc33c801105e61fdc57c864c82a726942b486f9149105363ce8d05135222cc53f4143947622cc050410b8716200207bcb090cfa186c1a182971abd03ce1e48689092d03ae1c283b5079d038e1c286d8819f06f40858d151b3a1974161406982a20eaa031c3ed072a31aa00cc18302fe262a004c019034e0022024c2e11191002600c80090a8e000c02485650afe1e743d4874b0eca007c14780090a8e000c00c80490aca15fc3d487650f3a3414459806307160f5c16e87a10e0a1e0c1ce897900d20edc14089b1074a0e9c22f82210eaa12f44da80cf05ca) (q (ReplayFast.packedGroup 6 0x2ecc0df88370c422bf41ef403997c6012c00180bd007210a44a5807713b6296c0318a8080f301e4001407793c6159c2bf879f0e16155454540678a76019a031c38300c5019e2ab82e709e5018e1df8555161e1c2c0b9879f03ca158c2bd403380c6280c031802d00ce018c01987371265019e031807d14a1018e0198063000e1cdc49385490772019c03d879f0f521c2c3b281cd19fa02940a4807f00ee190410182a701be210a03bc55d0aee06fc03b814b1bc638d457e818d174d01fe33e80d900ed019e02580391452019c3858bd680f715242bf84f10ace2882033c5490eba1e7c1ec8013140d018e019800700c61cdc03c8065050900e62bb81bf16121f6c56780670a2618d42328167070e046c01c406380fe0f0c031807a80ff0ee41e1804b00f6159c1a98ad480cf1574033407d8786159c03dc549030d01e6069864116f9019e33e8b09098a10ac6a5406585be2462031c56506ad012e1c781fe807309040258511099a03fa019c033140600e41e68049050900ce02988d500a600cc0d3893280b315d40df80d7159e1f6c0d64033877200cc0ec83210ec61d642784053837e15dc04d8e351d5e2b744f0809f063238b42ae800280572afc0158da1076e2222022c579058d00e601081bf007100fe2b38958807315dc0768e34806715241dc871103b21d8c3ac83d9139100ae2a488088037023404380268023006c00884a700360044069864116fa006c0088d2901a6190404b82a70bc207cc1378271005615dc034803300720804102807b06d638d40c6839516360994048851a806716ac33f80650cb62ae2015c01b0022034c3208b7d0c66006c00884470c8215740698d2905ee08140f98a6f054e0eb4138820700660e54015803900c6014c2b986c90836080430182650122372c09e8a928057034c03485ab0cfe019432d802b0d9100ce00d801101a6190417b82a7040e07cc1378271075a081469480690aba0164019803904523a341ba824f00fa04ca019c67f029600ae29b8b75092a12ac20a4011802200cc00d807f005500ce00d8011005600cc2bb82f704063abc71a8bb3008a2df422d82a1024600fc1b983470d5a1fa2022ceaf01f615dc17b82030c6e18f435586af08ce1fa431080ff019a046c04583d50bf22ae2019c1bf026100ae015820d003500ae00880ab0056006c176826d00f22ba40cf82f500662ce455e8a9b07b500ce0cf83a88057006c00880ab00663cd457482f700ce0114015406797820bdc35a86b108b614b4299867516e61b1c3628601006d011600d801100663cd46d98bc10c6e02dc33a80450a2e0b5c2d68eb701c100ce0558ae900360bdc00880b3006600ae101899d120e269c4c88af500261fc4015875d13660294385867d1a46215c1d68ba08067006c17b8011040600cc33e8b0900ce0d1c1d68309060e348c1ea854d007e08ac04282610c22146a033c01b05ee00440198b090c4600a40558ae902be02fc197806705320eca033c0110292006c17b8b090c4600a42ac8d2306e6047c03340bf961219f417b828d1e7200fc184808507aa08ac7a84033816602ac574801b05ee004410181210d562f2433a867b16fa0a8405280cb076203cc3cd817d00660cf409280bf01c1049611587c50b1214d42b98146824302cc0558ae900360bdc008820304f2045405b844f0d6e2df422d8f270a5a14cc05280cb024205ac00b87c501c2096c10080f302fa31a46338c0d10461bdc63a40f394be2bd409240e180360bdc008820304c2024428e40b780360bdc0088203015618dc31e80b701c2067c0908573023609141a383d5060e0d9c1008bad04c1038628b8c77003618f431b80110236091400283d50d3231cc05fc6110a3900ce019812118d502de055817d14e502ae008801b015604c42998539025a1fe2055c0110036025c05583b1026102ae00d8de30052188c19d80aa812f0bdc00d4067955602dc0ac83cb1429004600d820d01c2025c53e80b31292153c3198a410022297c18080b31292006c176826d150a1f940c580670e1207dc54683dd053e02fc4ce409781c202cc0088633012e295c070801b05da09b4079810303c60b4c0b98215090103ce18083c101c218cc00d82ed04da0dc409383dd0eb5025e00d82ed04da28dc49e8a650a9e03cc1d08af5031606fc0818d1503ee025c05f829e8023004400d4127934e03cc48340e195222a845168a57078603cc0704125927a00ac53240e192c202ce79a801a80cf060c033406385ea018a00dc01b15220bec7af40a18d72280402f406782a2154c344856b00ce028438040a78aba20e41c780e702561ada00dc0a713ee0edc00d8a7301c202ca075c3c1076e0f3c0a7875c81c32a9c2b783c10595006e053801b0167213c4dd401b93ee006c16e80a7154e15bc1db838b10320e2c1e28aab0d2a2fe4195875b02e63414230833e80370f1400d8aa1014e27dc1db838b079e1d6c6828489155601cc34a812714ad029e0538a7313ee28b413580eb07860edc00d8aa1070202cc4dd81bf0e6e15dc4b080c90eb61d743af874b0e161cd40a787050aaa295c5548b091b661f6c311863502aa3d9c55580a5159e046c23284770466056c02540b387022c6406440a782c626ec51680eb13ee006c55081a70aee0e2c06480a70296054a053c961071603243ae870b0aaa) (ReplayFast.packedGroup 6 0xe841e082dd051e1e7c3d0822d01f21d143828607036219940b98ebb06ea017c594404f8012001c67f83b50aba0c4414a804f1ba20754142805307820b74147833f044203c2032c3b500c30f140ea4029801200a402ec05d11fa0a9437c405d801215a437c894a805300244cf80091eda05240038d3d037a15741c48029006601b42628b8308fa123a019c35b0e0a06da014c0091eda05242b48afb000e33fc0de855d06220a54027813f005201b42b9840508c600cc14780398d2a018406a4029807205fc47280291501016e07c822d1a62092c1ba405592960d94545405383aa0a141e28390807b000452889331efa2732018c513096d002601e813b0d9a366431a857300123d747af8d5d1d6a10b4203806f04ae095466485e519ca3084018896a80970de41da8acc809305440ab8944808b00b43c38927000e074c4a583c315a20dc201bc10303c6024c0f6818d00a600da01dc0d30c8201a201cc5650af615143378e7f0a3d004e5218013147100de2ab8142806b0704199401586220052019c1c106b100a62b28140804b15a4022857e80430b9444c401b866a285a00cc03312f100060008311002a001c2bc81a5009100060038311002a029c0258311002a006403982f10002067c2648311002a007c2bc801b0a35007e13980fd08ca0304051401b8956006c09b81390202025200cc0191b66012a00cc00100b60c4400a857900aa007c053819f05ba012c33e816f0032146c268842d080e31b401a8c65049209340108c6a803f012c58486350c461f6c33e8311002a0004014801f01ce378c27380a104e600dc11783e91a4e0b6200fc311002a15e402587db0cfa028402d8001033e1324268851b080e007c01d802504a220a422280388077023c0324025803e012c02d85790a36101c18880150fb619f458480a102de188c0148635004a101c2ab82251f2200dc22e84e708ee1aec03840258aca012c2ab80010622005416c826101d20ce427984bb0a6a1b242c186810f3a34143c687ed004a13fa00fc05b0af2146c188801500aa012c3ed867d161202840b78001033e132431180290c6a15943de8e1500ca00ec02e803710520c2454d834304e608ec06e82d90e2a03a455f857f0f3a1ea4682874b0eca1fb4451801f114101960448457004e09cc23282d51b590176132803b044600dc01382731535016e188807300290066142801880970c4400a8579009301cc28b404584121e7a010cc770d3a31ca000c0071c6a0c4400a8579014e15dc01084f5106e0c64757805d0002145c2ab867d00ce051201dc2250c22099201ccc1b198a332c64384310069008602a80210622213c00a402180da0c4400a807300050056010801517ba018a012c1831325005600a802109ea012a00ac02d008a008427a800500920094182801505fa0e3c01d8062802b00941e58015091234143ce84f100ca252a012c4f5033e00e417e806309a204541e5856509ea15e4003802502fe122423485210e2e146c6a3842d080e024427e8c6d181a016c089406389ea3ad201cc4f5033e00940bf854918d2019401c8934809300b4022802109ea00140198063060a005417e838f009200ee2ac8b090cfa38540d18343046a0db41b7803b0222039c08480f71bc501262b280490afe1e7c3d4870b0eca12cc4b289990aaa23f200ac30509ea15e428b8b510ab22c246f1861b159609dc6228015003a06741f5811101ce0abc1b180f680c700140168579004213d40cf8077000e018c28d84ab18e101de27a819f00660bf463480638aca060c00c818511f5011601084f5039100262348008804300b400280211372001c0228549079621a407a8aa4808b011439b895e808b05bc02240218042000c2b9813a809315242a28902804301dc002802100c60124072895900f203d405d895280f325646d280f51a0a0a443ad8545016a25740d28918809301dc002802100c6252c2a483cb009101de01689b9005a00140108063000601dc0d2899f078626d43fa890880ef00cc142899e80c71cdc003404990d203d45434033933e0b7c4b64021800a00b4010402b8af62a2a010c06d0042012417e80c30ae600cc03b8063005625744788437151500ae03183cb0ad201b4010804900f200ac47340798a8a0d5203bcb510af22c2456781cf1949018e0368021009226d44cf834f121100ce036802100921ef4019856900c615144788a8b017227ca031c56906aa042c473403380da00840248d3d014a0bf44cf896d071615c464f862317cd001650180330009015601e85790aba1b3409482c6807305fc06740338d9a3c82002c02d000a001c39b8a17006625e2002c0050072069400340398af2008428b403381ca249a002c02d006615e417e804909ea145c33e8b09195615e4016804905fa13d428b84d10a36001c2168469080e1f6c31a8ca10b960ff43b787c10ce219543418037000a17ec3498ca7033e1a746348a1d003100ce03682fd00923294001857908d2043c25b8c45085a115c21f8455089230546518ca7194201542f580c6805b00e401681d30065014e255851a806700e40198a42807300cc029803900f2012e2bc80071a5219f428b40398072001c75780fb1c6a15dc0df806300962c240a68de280c700e40038eaf01f638d42bb81bf0aba012c182814b031a18345d3404b8aba))) (q (q (ReplayFast.packedGroup 5 0x96086802480130434004402b82fa012c06d875b0a4e1742008c6cd00310036086800c8003000400840238002008a014c0011555009e0008aa6804b0004550402180022aa200fc0011525006e00089608033000404c4015800227da009c001137500360008a56801700045394009800223d2003c001145900160008a9080070ed40ec400180020034002800b0006001c528838b0ace0024499854901ca05842bf810b131208dc3cf82dd0e16088467e8bd7025e05240178a528013000c00380050016003401d89cd076e069c03089888007002c0018009007a2352004c003000a0034005800906422354499843709e226243d4876500260ba400d4003800a000c006800b03e2235418a89cc800700340058009000601b42b28a4b11aa151c2c0879f0e161e0449981a713122c0c528400d801600245214005801600540168989002a002c002835114a1002e0058019001a069c00f8021076a05d40ea895f057e08da010c00b0032003400f83b5034e011408181e309ea001c2bc81d5046e07b40c68095006d007e00581a7001205d44a5400d8032002c18880090af200341c48025003e009c3c3891900420a12013c3b506421e1c0ea828507860f0416e892700361d82012c00b001215e4006801907120c44012801f80da0afc1ca801e804b00243c3894a803f00c465a401b84da18240df8eaf006a362408383d50139006600581a70032006c4ae86f90ace2a8a00dc1a707120d940ab866f007e00e200cc1a700120152006c1a70017002c027800b00120172005c0290016001c5e3801b005600941da815d02921f6c06b83890032007c1078027000e07542c183c1051e1e84006805a8033002400c828480570ed40a48389000e34a433281d50056160a012c065003700244cf8029000e002c00482a5178e052457d801b0fb6035c0de8009151e15cc2628acf08c6119408d84ef118e1eb414780d503223aec08e81fa80370e24019400b8016006c01280430ace10ec480404387121be448181570cde00e2012c3b50ad20f1407284350501006e00580090852012400d83bd06ca00944cc401b8012252c005c029000e0e245e381490016006c4da866f0072149403a878b0eca1d245fa40398a8a0ed42bd82b700571e7c1d087450c0d006e032800b8012267c1c4800700522f1c0a4800906220a9401587a10e0a06c40b98afb00c6010c00d828f01aa1a542b98bc7001603440de8039027e0c346c284250c762bc4297808280370024545801b0e2615ea021c009151d00a60148043009f01940ba890880870ed40048389000e33fc69e8f6d018a052402780430fb6075414280530b06) (ReplayFast.packedGroup 4 0x24005800d002a0dec064875b0e761d7400280090016003400a82df0056004c2bb83b507820dec1808311000225c4706400185522c6c1ca800105fa2e7400f400d803a0032004c01d001a005c0098011000a0004004802716f634143ad880c80472dec0134017802200040118007003a003400280af0ebe1b7c382875d0e8a0e14016801700420df4799815705fe1a045bb81b0802f002415f8016804700b40118577002e045c0044023832e041414d4017834e005a00fcb9b01510076011802e802f00a400d802d004600340a88017003a007c018817f1c6a004a018c02d18d5007e0118392803b0e24006401780460034014802d002e004c02b817f071231aa00bc0170036008c006802d1c6a0e240b98081003e008c0068151077a2c3c010840b18ba01340238cb1190630bc05687e0802f008c00683890036008c0068151005200b462e8c17008238440b48c6b003a005c185817f0bfe004c08a8b30805b00b40028011802200be0008008805b0ddc0008009004600341da802d00260f145fc875b1a0a00ba016c02d1c6900be5628026805b0d740b9800100120ddc011800d076a00bc0cb802d002500be00483cd004600341da817300da0fbc00981a70036054407187030e0a1c2c3af81c7015e02b400387ef002900b6195856f004d)) (q (ReplayFast.packedGroup 3 0x6002800d0012002c1e083710eb61d2c000802903063d22000c001000e15d40028019001a002400583c106e21d7c382875d0e8a04541da837b06020c44001839500360df40f88021096a003c028821e801f2ec45da85610d560ba4035400387820dec40b824303de0092000c005000600040094003801a0024005800300550006002800100070b8c0174001805e00140008017004e06fc1548009001600341808311022a03bc00780030eb61d7439d8745003a2ae4348868d0e0e0df41ea802116e61564204401d8552002400583c1001a0c44322873f057a0c3c13483b2802f0034004800b00521a240c94001800a) (ReplayFast.packedGroup 2 0x10d002200bc00680050012002c1e083710eb63414000802300250006002800d0012002c1e083710eba1d143ad874b022a0ed41bd8301062206fc000801505ca03ac00d81190ac20e542af82630aee00a40108059098a009425a854101622ed45d88c87187a1d3c23e827f19e9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26025 : (runProg 6 (evenMask 217) (s26025,get4 s26025 0) p26025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  intro h12 h16 h40 h56 h60 h64 h76 h80 h84 h94 h95 h103 h108 h120 h124 h126 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s26025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4158 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z908,Z5516,Z908,Z908⟩,⟨Z1735,(R Z6698 u64 64),Z1735,Z1735⟩,(R u113 Z2612 113)⟩,⟨⟨(R u12 Z159 12),(R (R Z4694 u56 56) u120 120),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1107,(R Z5725 u103 103),Z1107,Z1107⟩,⟨Z1962,(R (R Z7399 u16 16) u80 80),Z1962,Z1962⟩,Z2999⟩,⟨⟨Z332,(R Z5065 u103 103),Z332,Z332⟩,⟨(R u29 Z1255 29),(R Z6098 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2214 u44 44),Z3432⟩,⟨⟨(R u12 Z521 12),(R Z5239 u103 103),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u60 Z1420 60),Z6386,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3675⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4314,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z967 84),(R Z5560 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1800,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1800,Z1800⟩,(R Z2731 u125 125)⟩,⟨⟨(R u65 Z239 65),Z4772,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1143 u94 94),(R (R Z5807 u56 56) u120 120),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1996,(R (R Z7424 u16 16) u80 80),Z1996,Z1996⟩,(R u60 (R Z3076 u44 44) 60)⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5106,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1323,Z6178,Z1323,Z1323⟩,(R u45 Z2298 45),Z3491⟩,⟨⟨(R Z562 u76 76),(R Z5277 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1473 29),Z6458,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2507 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4388,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1022 84),Z5603,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1850,(R (R Z7038 u16 16) u80 80),Z1850,Z1850⟩,(R u126 Z2780 126)⟩,⟨⟨Z277,Z4816,Z277,Z277⟩,⟨Z1177,Z5954,Z1177,Z1177⟩,⟨(R u45 Z2095 45),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u65 Z441 65),Z5139,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1354 u94 94),Z6254,(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R (R u109 Z2328 109) u125 125),Z3546⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5426,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),(R Z6538 u40 40),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2524 49),Z3823⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4537 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1038 84),(R (R Z5659 u56 56) u120 120),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u45 Z1886 45),(R (R Z7200 u16 16) u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R u113 Z2934 113)⟩,⟨⟨Z296,Z4850,Z296,Z296⟩,⟨Z1204,Z6030,Z1204,Z1204⟩,⟨(R u108 Z2165 108),(R (R Z7475 u16 16) u80 80),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3335⟩,⟨⟨Z502,(R (R Z5183 u56 56) u120 120),Z502,Z502⟩,⟨Z1394,(R (R (R Z6319 u16 16) u40 40) u80 80),Z1394,Z1394⟩,(R u126 (R u109 Z2365 109) 126),Z3617⟩,⟨⟨(R Z748 u16 16),Z5459,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u95 95),(R Z6599 u64 64),(R (R (R Z1655 u80 80) u94 94) u95 95),(R (R (R Z1655 u80 80) u94 94) u95 95)⟩,(R u113 Z2557 113),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4194,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z923 84),Z5525,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1751,(R (R Z6716 u16 16) u80 80),Z1751,Z1751⟩,(R u113 Z2616 113)⟩,⟨⟨(R u84 Z177 84),Z4753,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1116,Z5733,Z1116,Z1116⟩,⟨Z1967,(R (R Z7407 u16 16) u80 80),Z1967,Z1967⟩,(R u60 Z3009 60)⟩,⟨⟨Z347,(R (R Z5069 u56 56) u120 120),Z347,Z347⟩,⟨(R u93 Z1287 93),Z6114,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u108 Z2222 108),Z3451⟩,⟨⟨Z528,(R (R Z5243 u56 56) u120 120),Z528,Z528⟩,⟨(R u60 (R u12 Z1429 12) 60),Z6410,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,(R u108 Z2467 108),Z3708⟩⟩,⟨⟨⟨Z35,Z4330,Z35,Z35⟩,⟨(R u84 Z971 84),(R (R Z5568 u56 56) u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1815,(R (R Z6932 u16 16) u80 80),Z1815,Z1815⟩,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨Z256,Z4777,Z256,Z256⟩,⟨Z1148,(R (R Z5843 u56 56) u120 120),Z1148,Z1148⟩,⟨Z2067,(R (R Z7430 u16 16) u80 80),Z2067,Z2067⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z386,Z5115,Z386,Z386⟩,⟨Z1330,Z6194,Z1330,Z1330⟩,(R u45 Z2305 45),Z3498⟩,⟨⟨(R u12 Z568 12),(R (R Z5281 u56 56) u120 120),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1477 29),Z6478,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2511 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4428,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1026 84),Z5619,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u108 Z1855 108),(R (R Z7072 u16 16) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2806⟩,⟨⟨Z284,(R (R Z4822 u56 56) u120 120),Z284,Z284⟩,⟨Z1184,Z5974,Z1184,Z1184⟩,⟨(R u109 Z2116 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨Z459,Z5143,Z459,Z459⟩,⟨(R Z1359 u94 94),Z6278,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u45 Z2333 45),Z3570⟩,⟨⟨(R Z693 u16 16),(R Z5435 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1565 29),Z6558,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2529 49),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4556,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,(R Z5680 u103 103),Z1042,Z1042⟩,⟨Z1924,(R (R Z7295 u16 16) u80 80),Z1924,Z1924⟩,(R u60 Z2950 60)⟩,⟨⟨Z300,(R (R Z4864 u56 56) u120 120),Z300,Z300⟩,⟨(R u84 Z1228 84),Z6046,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u108 Z2175 108),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3351⟩,⟨⟨(R Z506 u76 76),(R Z5214 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1402,(R (R Z6338 u16 16) u80 80),Z1402,Z1402⟩,(R u45 Z2386 45),Z3632⟩,⟨⟨(R Z776 u95 95),Z5475,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6626 u40 40) u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2577 49),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4218,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,(R Z5534 u103 103),Z928,Z928⟩,⟨Z1760,Z6770,Z1760,Z1760⟩,(R u84 Z2664 84)⟩,⟨⟨(R u84 Z186 84),Z4757,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1121,(R (R Z5743 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1973,(R (R Z7412 u16 16) u80 80),Z1973,Z1973⟩,(R u127 Z3042 127)⟩,⟨⟨(R Z351 u103 103),Z5093,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1307,Z6134,Z1307,Z1307⟩,Z2241,Z3456⟩,⟨⟨Z554,Z5253,Z554,Z554⟩,⟨(R u84 Z1444 84),Z6430,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R Z2485 u80 80),Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4338 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,Z5589,Z982,Z982⟩,⟨Z1822,(R (R (R Z6938 u16 16) u40 40) u80 80),Z1822,Z1822⟩,(R Z2759 u62 62)⟩,⟨⟨Z263,Z4802,Z263,Z263⟩,⟨Z1160,Z5899,Z1160,Z1160⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7434 u16 16) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨⟨Z398,Z5122,Z398,Z398⟩,⟨Z1337,Z6214,Z1337,Z1337⟩,(R u109 Z2315 109),Z3506⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R Z5288 u56 56) u103 103) u120 120),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1496 93),(R Z6501 u40 40),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2515 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4498 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1030 84),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u108 Z1859 108),(R (R Z7078 u16 16) u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u127 Z2831 127)⟩,⟨⟨Z288,(R Z4830 u103 103),Z288,Z288⟩,⟨Z1193,Z5990,Z1193,Z1193⟩,⟨Z2136,(R (R Z7459 u16 16) u80 80),Z2136,Z2136⟩,Z3317⟩,⟨⟨(R u12 Z471 12),Z5160,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1369,(R (R Z6302 u16 16) u80 80),Z1369,Z1369⟩,(R u109 Z2357 109),Z3591⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z5445,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R Z1628 u64 64),(R Z6567 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2549 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4623 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),Z5693,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1946 u40 40),(R (R (R Z7299 u16 16) u40 40) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R Z2971 u62 62)⟩,⟨⟨Z315,(R (R Z4885 u56 56) u120 120),Z315,Z315⟩,⟨(R u84 Z1233 84),Z6062,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2182,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2182,Z2182⟩,Z3357⟩,⟨⟨(R Z511 u76 76),(R Z5227 u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R Z1409 u95 95),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1409 u95 95),(R Z1409 u95 95)⟩,(R u127 (R u109 Z2411 109) 127),Z3639⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6666,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2587 49),(R (R Z4036 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4232,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,(R (R Z5547 u56 56) u120 120),Z954,Z954⟩,⟨Z1765,(R (R Z6784 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4764 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1131,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1131,Z1131⟩,⟨Z1989,(R (R Z7419 u16 16) u80 80),Z1989,Z1989⟩,(R u60 Z3054 60)⟩,⟨⟨Z356,(R (R Z5098 u56 56) u120 120),Z356,Z356⟩,⟨Z1316,Z6154,Z1316,Z1316⟩,(R (R u108 (R Z2292 u76 76) 108) u124 124),Z3464⟩,⟨⟨Z558,Z5261,Z558,Z558⟩,⟨(R u29 Z1469 29),(R Z6446 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2495 49),Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4352,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1018 84),(R (R Z5594 u56 56) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u108 Z1846 108),(R Z6951 u40 40),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2770⟩,⟨⟨Z268,(R (R Z4809 u56 56) u120 120),Z268,Z268⟩,⟨Z1169,(R Z5923 u40 40),Z1169,Z1169⟩,⟨(R Z2082 u120 120),(R (R Z7439 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u127 Z3242 127)⟩,⟨⟨(R Z405 u80 80),(R Z5130 u103 103),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1347,(R (R Z6234 u16 16) u80 80),Z1347,Z1347⟩,(R u109 Z2321 109),Z3531⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5299 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),Z6518,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2519 113),Z3811⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4528,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1034 84),Z5654,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1863,(R (R Z7188 u16 16) u80 80),Z1863,Z1863⟩,Z2916⟩,⟨⟨Z292,Z4840,Z292,Z292⟩,⟨(R Z1199 u95 95),Z6010,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R Z2159 u44 44),(R (R (R Z7464 u16 16) u40 40) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3325⟩,⟨⟨Z478,(R (R (R Z5168 u56 56) u103 103) u120 120),Z478,Z478⟩,⟨Z1382,(R (R Z6310 u16 16) u80 80),Z1382,Z1382⟩,(R u126 (R u109 Z2361 109) 126),Z3613⟩,⟨⟨Z724,Z5455,Z724,Z724⟩,⟨(R (R Z1632 u16 16) u64 64),Z6586,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u113 Z2553 113),Z3980⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4659 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,Z5718,Z1095,Z1095⟩,⟨Z1954,(R (R Z7305 u16 16) u80 80),Z1954,Z1954⟩,(R u126 Z2989 126)⟩,⟨⟨Z323,Z5060,Z323,Z323⟩,⟨Z1241,Z6082,Z1241,Z1241⟩,⟨Z2207,(R (R Z7747 u40 40) u64 64),Z2207,Z2207⟩,Z3382⟩,⟨⟨(R u12 Z516 12),(R (R Z5231 u56 56) u120 120),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1414,Z6362,Z1414,Z1414⟩,Z2435,Z3645⟩,⟨⟨(R Z904 u20 20),Z5509,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1723,Z6682,Z1723,Z1723⟩,(R u113 Z2602 113),Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4174 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z920 84),(R (R Z5517 u56 56) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1736,Z6702,Z1736,Z1736⟩,(R u113 Z2613 113)⟩,⟨⟨(R Z164 u20 20),(R (R Z4695 u56 56) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,(R Z5726 u103 103),Z1108,Z1108⟩,⟨Z1963,(R (R Z7400 u16 16) u80 80),Z1963,Z1963⟩,(R u60 Z3002 60)⟩,⟨⟨Z334,Z5066,Z334,Z334⟩,⟨(R u29 Z1261 29),Z6102,(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u108 Z2217 108),Z3433⟩,⟨⟨(R u12 Z522 12),Z5240,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z6390,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z3680⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4316,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z968 84),(R Z5561 u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1812 u103 103),Z6809,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2734⟩,⟨⟨Z244,Z4773,Z244,Z244⟩,⟨(R Z1145 u94 94),(R (R (R Z5819 u56 56) u103 103) u120 120),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R Z1998 u40 40),(R (R Z7425 u16 16) u80 80),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z5109,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1327,Z6182,Z1327,Z1327⟩,(R u45 Z2300 45),Z3493⟩,⟨⟨(R Z563 u76 76),Z5278,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1474 29),(R Z6462 u40 40),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2508 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4392 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1023 84),(R (R Z5604 u56 56) u120 120),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1851,(R (R Z7053 u16 16) u80 80),Z1851,Z1851⟩,(R Z2783 u120 120)⟩,⟨⟨Z281,Z4817,Z281,Z281⟩,⟨Z1178,Z5958,Z1178,Z1178⟩,⟨(R u45 Z2096 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩,⟨⟨(R u65 Z446 65),(R Z5140 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1355 u94 94),Z6258,(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2329,Z3547⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5427 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),Z6546,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2525 49),Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4538 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1039 84),Z5674,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1905 109),(R (R Z7271 u40 40) u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2942 u125 125)⟩,⟨⟨Z297,(R Z4851 u103 103),Z297,Z297⟩,⟨Z1209,Z6034,Z1209,Z1209⟩,⟨(R u108 Z2166 108),(R (R Z7477 u16 16) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3337⟩,⟨⟨Z503,Z5208,Z503,Z503⟩,⟨Z1395,(R (R Z6326 u16 16) u80 80),Z1395,Z1395⟩,Z2382,Z3618⟩,⟨⟨(R (R Z771 u80 80) u95 95),(R (R Z5460 u56 56) u120 120),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u95 95),(R Z6606 u40 40),(R (R (R Z1656 u80 80) u94 94) u95 95),(R (R (R Z1656 u80 80) u94 94) u95 95)⟩,(R u113 Z2558 113),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4196,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z924 84),Z5527,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1753,(R (R Z6733 u16 16) u80 80),Z1753,Z1753⟩,(R u113 Z2617 113)⟩,⟨⟨(R u84 Z179 84),Z4754,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1117,(R (R Z5734 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1969,(R (R Z7409 u16 16) u80 80),Z1969,Z1969⟩,(R Z3025 u63 63)⟩,⟨⟨(R Z348 u103 103),Z5088,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1292 93),Z6118,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u108 Z2223 108),Z3452⟩,⟨⟨Z531,Z5247,Z531,Z531⟩,⟨(R u60 (R u12 Z1432 12) 60),Z6414,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,(R u108 Z2472 108),Z3715⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4332,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z972 84),(R (R Z5573 u56 56) u120 120),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1817 u103 103),(R (R Z6933 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨Z258,(R (R Z4780 u56 56) u120 120),Z258,Z258⟩,⟨Z1154,(R (R Z5853 u56 56) u120 120),Z1154,Z1154⟩,⟨Z2069,(R (R Z7431 u16 16) u80 80),Z2069,Z2069⟩,(R u126 Z3195 126)⟩,⟨⟨Z389,Z5118,Z389,Z389⟩,⟨Z1333,Z6198,Z1333,Z1333⟩,(R u45 Z2312 45),Z3500⟩,⟨⟨(R u12 Z573 12),(R Z5285 u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1483 29),Z6482,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2512 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4452,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1027 84),(R (R Z5621 u56 56) u120 120),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1856,(R (R Z7073 u16 16) u80 80),Z1856,Z1856⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨Z285,Z4826,Z285,Z285⟩,⟨Z1186,Z5978,Z1186,Z1186⟩,⟨(R u109 Z2121 109),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u12 Z460 12),(R (R Z5144 u56 56) u120 120),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1360,(R (R Z6294 u16 16) u80 80),Z1360,Z1360⟩,(R u45 Z2334 45),Z3572⟩,⟨⟨(R Z694 u16 16),Z5436,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),Z6562,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2530 49),Z3856⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4576 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),(R Z5682 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1931,(R (R Z7296 u16 16) u80 80),Z1931,Z1931⟩,Z2956⟩,⟨⟨Z308,(R Z4868 u103 103),Z308,Z308⟩,⟨Z1229,Z6050,Z1229,Z1229⟩,⟨(R u108 Z2176 108),(R (R Z7484 u16 16) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3352⟩,⟨⟨(R Z507 u76 76),Z5217,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1406,(R (R Z6341 u16 16) u80 80),Z1406,Z1406⟩,(R u45 Z2393 45),Z3633⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5476,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6654,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2578 49),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4220,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z934,Z5535,Z934,Z934⟩,⟨Z1761,(R (R Z6780 u16 16) u80 80),Z1761,Z1761⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R Z189 u76 76),Z4759,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1124,(R (R Z5779 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1974,(R (R Z7413 u16 16) u80 80),Z1974,Z1974⟩,(R u127 Z3043 127)⟩,⟨⟨(R Z352 u103 103),(R Z5094 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1309,(R Z6138 u40 40),Z1309,Z1309⟩,(R u108 Z2270 108),Z3460⟩,⟨⟨Z555,(R (R Z5254 u56 56) u120 120),Z555,Z555⟩,⟨(R u84 Z1450 84),Z6434,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u49 Z2490 49),Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4340 u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,Z5591,Z988,Z988⟩,⟨Z1828,(R (R Z6940 u16 16) u80 80),Z1828,Z1828⟩,(R (R Z2760 u56 56) u62 62)⟩,⟨⟨Z264,Z4803,Z264,Z264⟩,⟨Z1161,Z5903,Z1161,Z1161⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z7435 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩,⟨⟨(R Z400 u80 80),(R (R Z5123 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1341,Z6218,Z1341,Z1341⟩,(R u109 Z2317 109),Z3527⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z5293,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R (R (R (R u93 Z1499 93) u94 94) u95 95) u125 125),(R Z6502 u40 40),(R (R (R (R u93 Z1499 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1499 93) u94 94) u95 95) u125 125)⟩,(R u113 Z2516 113),Z3794⟩⟩,⟨⟨⟨Z88,Z4516,Z88,Z88⟩,⟨(R u84 Z1031 84),(R (R Z5634 u56 56) u120 120),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1860,(R (R Z7080 u16 16) u80 80),Z1860,Z1860⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z289,Z4831,Z289,Z289⟩,⟨(R Z1195 u95 95),Z5994,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2144,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2144,Z2144⟩,Z3318⟩,⟨⟨(R u12 Z472 12),(R (R Z5161 u56 56) u120 120),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1374,(R (R Z6303 u16 16) u80 80),Z1374,Z1374⟩,(R u126 (R u109 Z2358 109) 126),Z3594⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R Z5446 u103 103),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6570 u40 40),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2550 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4634 u56 56) u103 103) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),(R (R Z5698 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1948 u40 40),(R (R Z7301 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u126 Z2978 126)⟩,⟨⟨Z318,(R (R Z4890 u56 56) u120 120),Z318,Z318⟩,⟨Z1235,Z6066,Z1235,Z1235⟩,⟨Z2187,Z7567,Z2187,Z2187⟩,Z3359⟩,⟨⟨Z512,Z5228,Z512,Z512⟩,⟨(R Z1411 u95 95),Z6350,(R Z1411 u95 95),(R Z1411 u95 95)⟩,(R u127 (R u109 Z2420 109) 127),Z3641⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5490 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6670 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2588 49),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4238 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z957 u20 20),(R Z5551 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1788,(R (R (R Z6785 u16 16) u40 40) u80 80),Z1788,Z1788⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z227 65),Z4769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1137,Z5797,Z1137,Z1137⟩,⟨Z1990,(R (R Z7421 u16 16) u80 80),Z1990,Z1990⟩,(R u60 Z3061 60)⟩,⟨⟨Z359,Z5102,Z359,Z359⟩,⟨Z1318,Z6162,Z1318,Z1318⟩,(R (R u108 (R Z2293 u76 76) 108) u124 124),Z3467⟩,⟨⟨(R Z559 u76 76),Z5262,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1470 29),Z6449,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2497 49),Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4354 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1019 84),Z5599,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1847,Z6959,Z1847,Z1847⟩,(R u126 Z2777 126)⟩,⟨⟨Z270,Z4813,Z270,Z270⟩,⟨Z1170,Z5935,Z1170,Z1170⟩,⟨Z2083,(R (R Z7440 u16 16) u80 80),Z2083,Z2083⟩,(R u127 Z3243 127)⟩,⟨⟨(R u1 Z408 1),Z5132,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,Z6238,Z1348,Z1348⟩,(R u109 Z2322 109),Z3536⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5303 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),Z6526,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2521 113),Z3813⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4532,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1035 84),(R Z5655 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u108 Z1864 108),(R (R Z7190 u16 16) u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u113 Z2921 113)⟩,⟨⟨Z293,(R Z4841 u103 103),Z293,Z293⟩,⟨(R Z1200 u95 95),Z6014,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R Z2160 u44 44),(R (R (R Z7465 u16 16) u40 40) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3327⟩,⟨⟨Z491,Z5173,Z491,Z491⟩,⟨Z1383,(R (R Z6314 u16 16) u80 80),Z1383,Z1383⟩,(R u109 Z2362 109),Z3614⟩,⟨⟨(R Z745 u16 16),(R Z5456 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1650,Z6590,Z1650,Z1650⟩,(R u113 Z2554 113),Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4660 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,Z5719,Z1096,Z1096⟩,⟨Z1956,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1956,Z1956⟩,(R u126 Z2990 126)⟩,⟨⟨Z328,Z5061,Z328,Z328⟩,⟨(R u84 Z1244 84),Z6086,(R u84 Z1244 84),(R u84 Z1244 84)⟩,Z2209,Z3385⟩,⟨⟨(R u12 Z517 12),Z5235,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u12 Z1416 12),Z6366,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R (R (R Z2456 u40 40) u44 44) u64 64),Z3649⟩,⟨⟨(R Z905 u20 20),Z5512,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1729,(R Z6686 u64 64),Z1729,Z1729⟩,(R u113 Z2603 113),Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4175 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z921 84),Z5523,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1737,(R Z6706 u64 64),Z1737,Z1737⟩,(R u113 Z2614 113)⟩,⟨⟨(R u84 Z173 84),(R (R Z4696 u56 56) u120 120),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1111,(R Z5727 u103 103),Z1111,Z1111⟩,⟨Z1965,(R (R Z7402 u16 16) u80 80),Z1965,Z1965⟩,(R u60 Z3003 60)⟩,⟨⟨Z340,Z5067,Z340,Z340⟩,⟨(R u93 Z1281 93),Z6106,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u108 Z2219 108),Z3434⟩,⟨⟨Z524,Z5241,Z524,Z524⟩,⟨(R u12 Z1425 12),Z6394,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z3682⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z969 84),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1813 u103 103),(R (R Z6902 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2744⟩,⟨⟨Z247,Z4775,Z247,Z247⟩,⟨(R Z1146 u94 94),(R (R (R Z5824 u56 56) u103 103) u120 120),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z1999 u40 40),(R (R (R Z7426 u16 16) u40 40) u80 80),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z380,Z5110,Z380,Z380⟩,⟨Z1328,Z6186,Z1328,Z1328⟩,(R u45 Z2302 45),Z3495⟩,⟨⟨Z564,Z5279,Z564,Z564⟩,⟨(R u29 Z1475 29),Z6470,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2509 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4406 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1024 84),(R Z5617 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u108 Z1852 108),(R (R Z7070 u16 16) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2787⟩,⟨⟨Z282,(R Z4818 u103 103),Z282,Z282⟩,⟨Z1180,Z5962,Z1180,Z1180⟩,⟨(R u109 Z2110 109),(R (R (R Z7445 u16 16) u40 40) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u127 (R (R Z3260 u95 95) u125 125) 127)⟩,⟨⟨(R u65 Z447 65),Z5141,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1356 u94 94),(R Z6262 u40 40),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u45 Z2330 45),Z3564⟩,⟨⟨Z671,Z5432,Z671,Z671⟩,⟨(R u29 Z1556 29),Z6550,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2526 49),Z3841⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4539 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1040 84),Z5675,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u109 Z1906 109),(R (R Z7293 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2946⟩,⟨⟨Z298,Z4852,Z298,Z298⟩,⟨Z1215,Z6038,Z1215,Z1215⟩,⟨(R u108 Z2173 108),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3339⟩,⟨⟨Z504,Z5211,Z504,Z504⟩,⟨Z1396,(R (R Z6330 u16 16) u80 80),Z1396,Z1396⟩,(R u45 Z2383 45),Z3619⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R (R Z5469 u56 56) u120 120),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6610 u40 40),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,Z2575,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4208,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z5528 u56 56) u120 120),Z926,Z926⟩,⟨Z1756,(R (R Z6764 u16 16) u80 80),Z1756,Z1756⟩,Z2628⟩,⟨⟨Z180,Z4755,Z180,Z180⟩,⟨Z1118,Z5738,Z1118,Z1118⟩,⟨Z1971,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1971,Z1971⟩,(R u127 Z3037 127)⟩,⟨⟨(R Z349 u103 103),Z5090,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1293 93),Z6122,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u108 Z2224 108),Z3454⟩,⟨⟨Z550,Z5249,Z550,Z550⟩,⟨Z1440,(R Z6418 u40 40),Z1440,Z1440⟩,(R u108 Z2473 108),Z3716⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4334,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,(R (R Z5577 u56 56) u120 120),Z979,Z979⟩,⟨Z1818,(R (R Z6934 u16 16) u80 80),Z1818,Z1818⟩,(R Z2757 u56 56)⟩,⟨⟨Z261,Z4799,Z261,Z261⟩,⟨Z1155,Z5879,Z1155,Z1155⟩,⟨Z2071,(R (R Z7432 u16 16) u80 80),Z2071,Z2071⟩,(R u126 Z3196 126)⟩,⟨⟨Z392,(R Z5119 u103 103),Z392,Z392⟩,⟨Z1335,(R Z6202 u40 40),Z1335,Z1335⟩,(R u109 Z2313 109),Z3501⟩,⟨⟨(R u12 Z579 12),(R Z5286 u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1493 93),Z6494,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2513 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4472,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1028 84),(R Z5625 u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1857,(R (R (R Z7074 u16 16) u40 40) u80 80),Z1857,Z1857⟩,(R Z2810 u56 56)⟩,⟨⟨Z286,Z4827,Z286,Z286⟩,⟨Z1187,Z5982,Z1187,Z1187⟩,⟨(R u109 Z2122 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u12 Z462 12),Z5158,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1365,(R (R Z6298 u16 16) u80 80),Z1365,Z1365⟩,(R u45 Z2336 45),Z3575⟩,⟨⟨(R Z695 u16 16),(R (R Z5439 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1606,(R Z6565 u64 64),Z1606,Z1606⟩,(R u49 Z2531 49),Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4596,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R (R Z7297 u16 16) u80 80),Z1943,Z1943⟩,(R u60 Z2961 60)⟩,⟨⟨Z309,(R (R Z4872 u56 56) u120 120),Z309,Z309⟩,⟨Z1230,Z6054,Z1230,Z1230⟩,⟨(R u108 Z2177 108),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3353⟩,⟨⟨(R Z508 u76 76),(R (R Z5218 u56 56) u120 120),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R Z1407 u95 95),(R (R Z6342 u16 16) u80 80),(R Z1407 u95 95),(R Z1407 u95 95)⟩,(R u45 Z2395 45),Z3635⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5477 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6658,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2579 49),(R (R Z4033 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4223 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,Z5537,Z936,Z936⟩,⟨Z1762,(R (R Z6781 u16 16) u80 80),Z1762,Z1762⟩,(R u49 Z2682 49)⟩,⟨⟨(R u1 Z195 1),(R Z4760 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1125,(R Z5789 u103 103),Z1125,Z1125⟩,⟨Z1975,(R (R (R Z7415 u16 16) u40 40) u80 80),Z1975,Z1975⟩,(R u127 Z3044 127)⟩,⟨⟨Z353,Z5096,Z353,Z353⟩,⟨Z1310,Z6146,Z1310,Z1310⟩,(R u108 (R Z2290 u76 76) 108),Z3462⟩,⟨⟨Z556,Z5259,Z556,Z556⟩,⟨(R (R Z1462 u76 76) u124 124),Z6438,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u49 Z2491 49),Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4344,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1016 84),Z5592,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1834,(R (R Z6944 u16 16) u80 80),Z1834,Z1834⟩,(R u126 Z2768 126)⟩,⟨⟨Z265,Z4804,Z265,Z265⟩,⟨Z1165,Z5907,Z1165,Z1165⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R (R Z7436 u16 16) u40 40) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩,⟨⟨Z402,Z5127,Z402,Z402⟩,⟨Z1342,(R Z6229 u64 64),Z1342,Z1342⟩,(R u109 Z2318 109),Z3528⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z5294 u56 56) u120 120),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1501 29),(R Z6503 u40 40),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2517 113),Z3799⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4520,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1032 84),(R (R Z5639 u56 56) u120 120),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u108 Z1861 108),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z2893⟩,⟨⟨Z290,(R (R Z4834 u56 56) u120 120),Z290,Z290⟩,⟨(R Z1196 u95 95),(R Z5998 u40 40),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2156,(R (R (R Z7462 u16 16) u40 40) u80 80),Z2156,Z2156⟩,Z3319⟩,⟨⟨(R u12 Z473 12),(R Z5166 u103 103),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1380,(R (R Z6306 u16 16) u80 80),Z1380,Z1380⟩,(R u109 Z2359 109),Z3595⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z5449,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6578,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u113 Z2551 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,(R (R Z7303 u16 16) u80 80),Z1951,Z1951⟩,(R u126 Z2979 126)⟩,⟨⟨Z320,(R (R Z4894 u56 56) u120 120),Z320,Z320⟩,⟨(R u84 Z1238 84),(R Z6070 u40 40),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2189,(R Z7707 u40 40),Z2189,Z2189⟩,Z3373⟩,⟨⟨(R u12 Z513 12),Z5229,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1412 u95 95),Z6354,(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u109 Z2421 109),Z3642⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5495 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6674,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2589 49),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4239 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z959 u20 20),Z5554,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1789,(R (R Z6789 u16 16) u80 80),Z1789,Z1789⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z232 65),Z4770,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,(R (R Z5798 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1994,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1994,Z1994⟩,(R u60 Z3067 60)⟩,⟨⟨Z365,Z5103,Z365,Z365⟩,⟨Z1321,Z6170,Z1321,Z1321⟩,(R (R u108 (R Z2294 u76 76) 108) u124 124),Z3488⟩,⟨⟨(R Z560 u76 76),Z5263,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1471 29),Z6451,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2505 49),Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4356 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1020 84),(R Z5600 u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1848,(R Z6984 u40 40),Z1848,Z1848⟩,(R u126 Z2778 126)⟩,⟨⟨Z275,Z4814,Z275,Z275⟩,⟨Z1172,Z5939,Z1172,Z1172⟩,⟨(R u45 Z2084 45),(R (R Z7441 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u65 Z434 65),Z5133,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,Z6242,Z1349,Z1349⟩,(R u109 Z2324 109),Z3538⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5419,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),(R Z6530 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2522,Z3816⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4534,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1036 84),Z5657,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1867,(R (R Z7191 u16 16) u80 80),Z1867,Z1867⟩,(R u113 Z2928 113)⟩,⟨⟨Z294,(R (R Z4845 u56 56) u120 120),Z294,Z294⟩,⟨Z1201,Z6018,Z1201,Z1201⟩,⟨(R Z2162 u44 44),(R (R (R Z7466 u16 16) u40 40) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3328⟩,⟨⟨Z492,(R (R Z5174 u56 56) u120 120),Z492,Z492⟩,⟨Z1389,(R (R (R Z6317 u16 16) u40 40) u80 80),Z1389,Z1389⟩,(R u126 (R u109 Z2363 109) 126),Z3615⟩,⟨⟨(R Z746 u16 16),Z5457,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1653 u80 80) u94 94) u95 95),Z6594,(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R (R Z1653 u80 80) u94 94) u95 95)⟩,(R u113 Z2555 113),Z3991⟩⟩,⟨⟨⟨Z139,(R (R Z4679 u56 56) u120 120),Z139,Z139⟩,⟨Z1101,Z5720,Z1101,Z1101⟩,⟨Z1960,Z7323,Z1960,Z1960⟩,(R u126 Z2991 126)⟩,⟨⟨Z329,Z5062,Z329,Z329⟩,⟨(R Z1251 u120 120),Z6090,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R Z2211 u44 44),Z3395⟩,⟨⟨(R u12 Z518 12),Z5236,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u60 Z1417 60),Z6378,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R (R (R Z2457 u16 16) u40 40) u44 44),Z3651⟩,⟨⟨(R Z906 u20 20),Z5514,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1733,Z6690,Z1733,Z1733⟩,(R u113 Z2604 113),Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4176 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z922 84),(R Z5524 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1749,(R Z6710 u64 64),Z1749,Z1749⟩,(R u113 Z2615 113)⟩,⟨⟨Z174,Z4751,Z174,Z174⟩,⟨Z1114,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1114,Z1114⟩,⟨Z1966,(R (R (R Z7403 u16 16) u40 40) u80 80),Z1966,Z1966⟩,(R u60 Z3008 60)⟩,⟨⟨Z343,Z5068,Z343,Z343⟩,⟨(R u93 Z1286 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u108 Z2220 108),Z3437⟩,⟨⟨Z525,Z5242,Z525,Z525⟩,⟨(R u60 Z1426 60),Z6402,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u108 Z2466 108),Z3684⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4328,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z970 84),Z5567,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1814 u103 103),(R Z6916 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2753⟩,⟨⟨Z255,(R Z4776 u103 103),Z255,Z255⟩,⟨(R Z1147 u94 94),(R (R (R Z5828 u56 56) u103 103) u120 120),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2001 u40 40),(R (R Z7428 u16 16) u80 80),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z383,(R (R Z5111 u56 56) u120 120),Z383,Z383⟩,⟨Z1329,Z6190,Z1329,Z1329⟩,(R u45 Z2304 45),Z3496⟩,⟨⟨(R u12 Z567 12),Z5280,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1476 29),Z6474,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2510 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4408 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1025 84),Z5618,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u108 Z1853 108),(R (R Z7071 u16 16) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2803⟩,⟨⟨Z283,Z4820,Z283,Z283⟩,⟨Z1181,(R (R Z5970 u16 16) u80 80),Z1181,Z1181⟩,⟨(R u109 Z2115 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨Z455,Z5142,Z455,Z455⟩,⟨(R Z1358 u94 94),Z6270,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u45 Z2331 45),Z3566⟩,⟨⟨(R Z692 u16 16),Z5434,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1564 29),Z6554,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2528 49),Z3847⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4540 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1041 84),(R (R Z5676 u56 56) u120 120),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1920 u103 103),(R (R Z7294 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u60 Z2949 60)⟩,⟨⟨Z299,(R (R Z4855 u56 56) u120 120),Z299,Z299⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z6042 u16 16) u80 80),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u108 Z2174 108),(R (R Z7481 u16 16) u80 80),(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3341⟩,⟨⟨Z505,Z5213,Z505,Z505⟩,⟨Z1400,(R (R Z6334 u16 16) u80 80),Z1400,Z1400⟩,(R u45 Z2384 45),Z3620⟩,⟨⟨(R (R Z774 u80 80) u95 95),Z5474,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6614 u40 40),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2576 49),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4212,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,Z5533,Z927,Z927⟩,⟨Z1759,Z6766,Z1759,Z1759⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨(R u84 Z183 84),Z4756,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1119,(R (R Z5739 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1972,(R (R Z7411 u16 16) u80 80),Z1972,Z1972⟩,(R u127 Z3038 127)⟩,⟨⟨(R Z350 u103 103),Z5091,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1304,Z6130,Z1304,Z1304⟩,(R u108 Z2225 108),Z3455⟩,⟨⟨Z551,(R Z5250 u103 103),Z551,Z551⟩,⟨(R u84 Z1441 84),Z6426,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u108 Z2478 108),Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4336,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,Z5587,Z980,Z980⟩,⟨Z1821,(R (R Z6935 u16 16) u80 80),Z1821,Z1821⟩,(R (R Z2758 u56 56) u62 62)⟩,⟨⟨Z262,Z4800,Z262,Z262⟩,⟨Z1158,Z5883,Z1158,Z1158⟩,⟨Z2074,(R (R (R Z7433 u16 16) u64 64) u80 80),Z2074,Z2074⟩,(R u126 Z3198 126)⟩,⟨⟨Z395,Z5121,Z395,Z395⟩,⟨Z1336,Z6210,Z1336,Z1336⟩,(R u109 Z2314 109),Z3505⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z5287 u103 103),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1494 93),Z6498,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2514 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4492,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1029 84),(R Z5626 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u108 Z1858 108),(R (R Z7076 u16 16) u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u127 Z2828 127)⟩,⟨⟨Z287,Z4829,Z287,Z287⟩,⟨Z1190,Z5986,Z1190,Z1190⟩,⟨Z2133,(R (R Z7457 u16 16) u80 80),Z2133,Z2133⟩,(R u126 Z3306 126)⟩,⟨⟨(R u12 Z470 12),Z5159,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1368,(R (R Z6301 u16 16) u80 80),Z1368,Z1368⟩,(R u45 Z2338 45),Z3589⟩,⟨⟨Z696,Z5443,Z696,Z696⟩,⟨(R Z1627 u16 16),(R Z6566 u64 64),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2532 49),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4608 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),Z5688,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1945 u40 40),(R (R Z7298 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u60 Z2962 60)⟩,⟨⟨Z310,(R Z4876 u103 103),Z310,Z310⟩,⟨(R u84 Z1232 84),Z6058,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u108 Z2178 108),(R (R Z7486 u16 16) u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3355⟩,⟨⟨(R Z509 u76 76),Z5224,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1408 u95 95),(R (R Z6343 u16 16) u80 80),(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R u45 Z2397 45),Z3637⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5483 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6662,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2586 49),(R (R Z4034 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4224 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z953,(R (R Z5538 u56 56) u120 120),Z953,Z953⟩,⟨Z1763,(R (R Z6782 u16 16) u80 80),Z1763,Z1763⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z221 65),Z4761,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1128,(R Z5790 u103 103),Z1128,Z1128⟩,⟨Z1976,(R (R Z7417 u16 16) u80 80),Z1976,Z1976⟩,(R Z3049 u124 124)⟩,⟨⟨Z354,Z5097,Z354,Z354⟩,⟨Z1315,Z6150,Z1315,Z1315⟩,(R (R u108 (R Z2291 u76 76) 108) u124 124),Z3463⟩,⟨⟨Z557,(R Z5260 u103 103),Z557,Z557⟩,⟨(R u29 Z1468 29),Z6442,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2492 49),Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4350,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1017 84),Z5593,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1845,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1845,Z1845⟩,(R u126 Z2769 126)⟩,⟨⟨Z267,(R Z4805 u103 103),Z267,Z267⟩,⟨Z1167,Z5915,Z1167,Z1167⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7438 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨(R Z404 u80 80),Z5129,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1343,(R Z6231 u64 64),Z1343,Z1343⟩,(R u109 Z2319 109),Z3530⟩,⟨⟨Z618,Z5298,Z618,Z618⟩,⟨(R u29 Z1502 29),Z6514,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2518 113),Z3800⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4524 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1033 84),(R (R Z5643 u56 56) u120 120),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u108 Z1862 108),(R (R Z7151 u40 40) u64 64),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u49 Z2895 49)⟩,⟨⟨Z291,Z4838,Z291,Z291⟩,⟨(R Z1198 u95 95),Z6006,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R Z2158 u44 44),(R (R (R Z7463 u16 16) u40 40) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3320⟩,⟨⟨(R u12 Z475 12),(R Z5167 u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1381,(R (R Z6307 u16 16) u80 80),Z1381,Z1381⟩,(R u109 Z2360 109),Z3596⟩,⟨⟨(R Z722 u94 94),(R (R Z5450 u56 56) u120 120),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6582,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u113 Z2552 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1091,(R Z5717 u103 103),Z1091,Z1091⟩,⟨Z1953,(R (R Z7304 u16 16) u80 80),Z1953,Z1953⟩,Z2982⟩,⟨⟨Z321,Z5058,Z321,Z321⟩,⟨(R u84 Z1239 84),Z6078,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2204,(R (R Z7711 u40 40) u64 64),Z2204,Z2204⟩,Z3375⟩,⟨⟨(R u12 Z515 12),Z5230,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1413,Z6358,Z1413,Z1413⟩,(R u127 (R u109 Z2424 109) 127),Z3644⟩,⟨⟨Z883,(R (R Z5499 u56 56) u120 120),Z883,Z883⟩,⟨Z1712,Z6678,Z1712,Z1712⟩,(R u49 Z2591 49),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4240 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z960 u20 20),(R (R Z5555 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1791,(R (R Z6791 u16 16) u80 80),Z1791,Z1791⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z233 65),Z4771,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1142 u94 94),(R (R Z5803 u56 56) u120 120),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1995,(R (R Z7423 u16 16) u80 80),Z1995,Z1995⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z5104,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1322,(R (R Z6174 u16 16) u80 80),Z1322,Z1322⟩,(R u45 Z2297 45),Z3489⟩,⟨⟨(R Z561 u76 76),(R (R Z5264 u56 56) u120 120),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1472 29),Z6454,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2506 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4384,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1021 84),Z5602,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u108 Z1849 108),(R (R Z7015 u40 40) u64 64),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2779⟩,⟨⟨Z276,Z4815,Z276,Z276⟩,⟨Z1175,Z5947,Z1175,Z1175⟩,⟨(R u45 Z2089 45),(R (R Z7442 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5134 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,Z6246,Z1353,Z1353⟩,(R u109 Z2326 109),Z3545⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5422,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z6534,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2523 49),Z3821⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4536,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1037 84),Z5658,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u45 Z1873 45),(R (R Z7197 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2933 113)⟩,⟨⟨Z295,Z4849,Z295,Z295⟩,⟨Z1203,(R Z6026 u64 64),Z1203,Z1203⟩,⟨(R u108 Z2164 108),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3333⟩,⟨⟨Z495,(R (R Z5179 u56 56) u120 120),Z495,Z495⟩,⟨Z1390,(R (R (R Z6318 u16 16) u40 40) u80 80),Z1390,Z1390⟩,(R u109 Z2364 109),Z3616⟩,⟨⟨(R Z747 u16 16),Z5458,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z6598 u64 64),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,(R u113 Z2556 113),Z3992⟩⟩,⟨⟨⟨Z141,(R (R Z4693 u56 56) u120 120),Z141,Z141⟩,⟨Z1102,(R (R Z5721 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1961,(R (R Z7376 u40 40) u64 64),Z1961,Z1961⟩,(R Z2996 u124 124)⟩,⟨⟨Z331,Z5064,Z331,Z331⟩,⟨Z1254,Z6094,Z1254,Z1254⟩,(R Z2212 u44 44),Z3399⟩,⟨⟨(R u12 Z519 12),Z5238,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u12 Z1419 12),Z6382,(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3672⟩,⟨⟨(R Z907 u20 20),Z5515,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1734,Z6694,Z1734,Z1734⟩,(R u113 Z2605 113),Z4156⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26025 ok26025)
