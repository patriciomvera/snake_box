import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s28527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913528579162128) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 9297870665461944008728) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 1135002771931119662) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 130857722511368) (lf 15369543845) (lf 15369543845))) (node (node (lf 79790579942186610048679940) (lf 1008900885470511148) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745468587) (lf 6641584558137745408030) (lf 11745468587) (lf 11745468587)) (node (lf 6510207049) (lf 8265060184905422045248) (lf 6510207049) (lf 6510207049)) (node (lf 139104664330421) (lf 7305793440084505690132) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 96217938911367) (lf 117660831105096) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308920467) (lf 6420241649148895789096) (lf 16308920467) (lf 16308920467)) (node (lf 119311441649815) (lf 138004682358798) (lf 119311441649815) (lf 119311441649815)) (node (lf 3383707) (lf 15973515332) (lf 3383707) (lf 3383707))) (node (node (lf 118208171532435) (lf 7895981161854204739600) (lf 118208171532435) (lf 118208171532435)) (node (lf 105565532881048) (lf 94563234922540) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101305045) (lf 127556637646918) (lf 15101305045) (lf 15101305045)) (node (lf 3293509) (lf 1044943977549709368) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597587) (lf 954852741401444376) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 9297933715856727310360) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878448541828) (lf 8265006135112823734324) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638249700) (lf 1153056753933271052) (lf 15638249700) (lf 15638249700))) (node (node (lf 756688309946753158) (lf 1008913530592428078) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 130304812884109) (lf 7822194193255813709854) (lf 130304812884109) (lf 130304812884109)) (node (lf 16309199059) (lf 963886874261880904) (lf 16309199059) (lf 16309199059)) (node (lf 16577773782) (lf 15838920726) (lf 16577773782) (lf 16577773782))) (node (node (lf 79724123619464) (lf 117658683621454) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322573461) (lf 9297942731852075089960) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348761) (lf 138004682424342) (lf 53332287348761) (lf 53332287348761)) (node (lf 3408153) (lf 17181638744) (lf 3408153) (lf 3408153))) (node (node (lf 48929945329673) (lf 7896017190651223769104) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466539) (lf 1008900880974020652) (lf 1466539) (lf 1466539)) (node (lf 6375989279) (lf 140754334695542) (lf 6375989279) (lf 6375989279)) (node (lf 3539291) (lf 9002902928456405270596) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221568645) (lf 86866653634590) (lf 13221568645) (lf 13221568645)) (node (lf 1035920284480454790) (lf 8264952076524132401176) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286983) (lf 8265105214304626065460) (lf 5973286983) (lf 5973286983)) (node (lf 139104127590573) (lf 9002749776382260445198) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5167489029) (lf 10939383862) (lf 5167489029) (lf 5167489029)) (node (lf 131404458745999) (lf 8264952079822667284510) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311307530389) (lf 9298167936022699835476) (lf 119311307530389) (lf 119311307530389)) (node (lf 208915598639164) (lf 1153056754604359702) (lf 208915598639164) (lf 208915598639164))) (node (node (lf 3556941829) (lf 6641512492847125954576) (lf 3556941829) (lf 3556941829)) (node (lf 65424767508519) (lf 7822284270745919422504) (lf 65424767508519) (lf 65424767508519)) (node (lf 1008925627905638552) (lf 747687708499165220) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3309861) (lf 1044926384021225508) (lf 3309861) (lf 3309861))) (node (node (lf 972861642219094152) (lf 8265006115321614434320) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559221) (lf 9298167914032467279916) (lf 12953559221) (lf 12953559221)) (node (lf 140752589652184) (lf 15838806024) (lf 140752589652184) (lf 140752589652184)) (node (lf 3187075) (lf 1071975471858253894) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764917767) (lf 1008913530189774888) (lf 4764917767) (lf 4764917767)) (node (lf 101716168335497) (lf 963853888912949272) (lf 101716168335497) (lf 101716168335497)) (node (lf 112713566560397) (lf 117653516173366) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662515) (lf 90169885884436) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 105558351306816) (lf 1171471) (lf 1171471)) (node (lf 4362444841) (lf 954849988058873886) (lf 4362444841) (lf 4362444841)) (node (lf 9003002018649834291348) (lf 698140415009931276) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141304157438144) (lf 15973269542) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1237015) (lf 8264852992934283558928) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 783720897994670124) (lf 3825655849) (lf 3825655849)) (node (lf 1728715) (lf 138004682555430) (lf 1728715) (lf 1728715)) (node (lf 3522869) (lf 140753058955300) (lf 3522869) (lf 3522869))) (node (node (lf 1288081174635470870) (lf 8265096187314162008080) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 516127) (lf 7896071250339426730030) (lf 516127) (lf 516127)) (node (lf 1990851) (lf 9076680864566774104072) (lf 1990851) (lf 1990851)) (node (lf 734173610343907344) (lf 1108013066178445400) (lf 734173610343907344) (lf 734173610343907344))))) (node (node (node (node (lf 1138821) (lf 774702701744513048) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 7084306412609045069848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 8265105211006091182126) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 78074720927756) (lf 6912794663) (lf 6912794663))) (node (node (lf 79791760605869320014209030) (lf 810743601377476654) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15772016811) (lf 7527028273677414498334) (lf 15772016811) (lf 15772016811)) (node (lf 647185) (lf 1135012667535769664) (lf 647185) (lf 647185)) (node (lf 1135041812513849524) (lf 1044953870738587668) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 783713206245908614) (lf 138546787188803) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339638464533) (lf 774711500119310376) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 891797948303196180) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 118760544075846) (lf 3293449) (lf 3293449))) (node (node (lf 963857191877664914) (lf 783705504831881232) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 516147) (lf 1135001672419295276) (lf 516147) (lf 516147)) (node (lf 16980353237) (lf 1098987171132375110) (lf 16980353237) (lf 16980353237)) (node (lf 3227975) (lf 130857454469176) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 1134990677303123992) (lf 1409359877) (lf 1409359877)) (node (lf 30239724199943) (lf 783709902878392344) (lf 30239724199943) (lf 30239724199943)) (node (lf 47834058006599) (lf 963869282075738164) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638249640) (lf 90169483231246) (lf 15638249640) (lf 15638249640))) (node (node (lf 11476770955) (lf 918841538447507508) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763674252) (lf 7084333437505344225310) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8929188018558074372242) (lf 1135024762163740744) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986683961) (lf 1044925283570057238) (lf 7986683961) (lf 7986683961))) (node (node (lf 1543675923) (lf 138549404860494) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 7527082322370501181480) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332425) (lf 13288824902) (lf 53332287332425) (lf 53332287332425)) (node (lf 3440925) (lf 16510681206) (lf 3440925) (lf 3440925))) (node (node (lf 10330573028832560971784) (lf 79169669480464) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056363) (lf 7896125292435443646508) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 1044916486537379848) (lf 14967038111) (lf 14967038111)) (node (lf 3440993) (lf 1071975471724036164) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074183301) (lf 1008913529518686238) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174565) (lf 918817891968008216) (lf 31338833174565) (lf 31338833174565)) (node (lf 4899512329) (lf 954868679756480566) (lf 4899512329) (lf 4899512329)) (node (lf 1135037413930598572) (lf 1153030365788028942) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112709673787531) (lf 117658683621430) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176664260750) (lf 918821190502891550) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510599237781) (lf 738675560167014408) (lf 121510599237781) (lf 121510599237781)) (node (lf 9445872513900345131228) (lf 108862657576996) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 117108257235091) (lf 7526956208386795044880) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855654) (lf 954855485617012776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 1130512369127571492) (lf 778333) (lf 778333)) (node (lf 3227943) (lf 1044936279626022948) (lf 3227943) (lf 3227943))) (node (node (lf 972878684850651272) (lf 963849490866438160) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 16980091061) (lf 8264952088618760306734) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 17180983304) (lf 1892581) (lf 1892581)) (node (lf 3416479) (lf 129757942956102) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208302727) (lf 810742494416699427) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160357) (lf 8265060162915189489688) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886822541) (lf 1008922871206674486) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 108861583835156) (lf 2007157) (lf 2007157))) (node (node (lf 25840603750411) (lf 1008913531800387648) (lf 25840603750411) (lf 25840603750411)) (node (lf 532525) (lf 918821190637289502) (lf 532525) (lf 532525)) (node (lf 48934106488855) (lf 828747552983023628) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 108863999754296) (lf 3162371) (lf 3162371))) (node (node (lf 30238247673863) (lf 7084306408210998558736) (lf 30238247673863) (lf 30238247673863)) (node (lf 4362543157) (lf 8264925065921484406828) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 891813891691561016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359035) (lf 1153022670817132582) (lf 3359035) (lf 3359035))) (node (node (lf 855771350710796430) (lf 9298167898639304491024) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105565935485086) (lf 95662746697774) (lf 105565935485086) (lf 105565935485086)) (node (lf 7852564549) (lf 1071965572092706824) (lf 7852564549) (lf 7852564549)) (node (lf 810737552788455440) (lf 15973843176) (lf 810737552788455440) (lf 810737552788455440))))) (node (node (node (node (lf 1138823) (lf 89620398653464) (lf 1138823) (lf 1138823)) (node (lf 95119098552453) (lf 8264898033328603856920) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926090784102505085681668) (lf 98960878780468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257831) (lf 15838838796) (lf 15638257831) (lf 15638257831))) (node (node (lf 92919001325703) (lf 95668450951214) (lf 92919001325703) (lf 92919001325703)) (node (lf 3020251173) (lf 8264898036627138740254) (lf 3020251173) (lf 3020251173)) (node (lf 630801) (lf 9298122889031309770816) (lf 630801) (lf 630801)) (node (lf 974935) (lf 130857722609684) (lf 974935) (lf 974935))) (node (node (lf 1140973577) (lf 112163272900684) (lf 1140973577) (lf 1140973577)) (node (lf 93089501971846011145191444) (lf 6641611585233067819048) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076770979996205891734) (lf 10403102742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244301) (lf 134153707094086) (lf 3244301) (lf 3244301))) (node (node (lf 1253401) (lf 8264925050528321617936) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 7822284272944942678060) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 138004682965080) (lf 6510338135) (lf 6510338135)) (node (lf 3424597) (lf 130857722904632) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483134469) (lf 810737553727979550) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 8264925054926368129048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 126458200121538) (lf 8265060178308352278580) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906726059) (lf 135249460641806) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 1008913530995081268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154468903) (lf 7895990176750040891422) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 1008918473160114252) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716105588792) (lf 9076545764274534137878) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 12013723795) (lf 1135023665269669972) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 9297969753449839362088) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288969) (lf 2056424) (lf 6510288969) (lf 6510288969)) (node (lf 3408159) (lf 16510713974) (lf 3408159) (lf 3408159))) (node (node (lf 101715094462601) (lf 963849490866290704) (lf 101715094462601) (lf 101715094462601)) (node (lf 532541) (lf 963864884029276204) (lf 532541) (lf 532541)) (node (lf 1585320401457348696) (lf 7305586267904576503816) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309923) (lf 130857454567492) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1006706695) (lf 783718705078321192) (lf 1006706695) (lf 1006706695)) (node (lf 31338833174537) (lf 1134990677303017496) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302231115) (lf 112155286896694) (lf 5302231115) (lf 5302231115)) (node (lf 16040935654) (lf 129757942497294) (lf 16040935654) (lf 16040935654))) (node (node (lf 112711552868493) (lf 123156241842230) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154485265) (lf 1134993975837900830) (lf 3154485265) (lf 3154485265)) (node (lf 134705007206597) (lf 127553751810056) (lf 134705007206597) (lf 134705007206597)) (node (lf 25636552798) (lf 15973253156) (lf 25636552798) (lf 25636552798))) (node (node (lf 117110136316053) (lf 6198817656675055681552) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 1008898681950814248) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 828753601303609382) (lf 1810643) (lf 1810643)) (node (lf 3457327) (lf 1044942876695887908) (lf 3457327) (lf 3457327))) (node (node (lf 156134677839884) (lf 7822338300747308433424) (lf 156134677839884) (lf 156134677839884)) (node (lf 4362592303) (lf 95662746550318) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 9002758780282980319240) (lf 1876131) (lf 1876131)) (node (lf 3359103) (lf 1099008064738984006) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13355835527) (lf 864785690750451747) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962468516) (lf 1008889885857792024) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1062970472097464460) (lf 1135030259721961526) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7852564533) (lf 15973122068) (lf 7852564533) (lf 7852564533))) (node (node (lf 81605370723237347941498886) (lf 112163272884296) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 335889) (lf 963857187447881758) (lf 335889) (lf 335889)) (node (lf 103366625961301253300994070) (lf 130852286726156) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3260675) (lf 15973417016) (lf 3260675) (lf 3260675))) (node (node (lf 30238650327047) (lf 8264898028930557345808) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362543145) (lf 7527082324569524437036) (lf 4362543145) (lf 4362543145)) (node (lf 8389402717) (lf 140754334187576) (lf 8389402717) (lf 8389402717)) (node (lf 3375425) (lf 129757942693926) (lf 3375425) (lf 3375425))) (node (node (lf 8191210140077751713934) (lf 6641539518842936737816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197728441) (lf 1135002771931070510) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443580645) (lf 1044953869933281288) (lf 16443580645) (lf 16443580645)) (node (lf 79169669586960) (lf 1108019664321953908) (lf 79169669586960) (lf 79169669586960))))) (node (node (node (node (lf 1204363) (lf 83567716098072) (lf 1204363) (lf 1204363)) (node (lf 125906229436549) (lf 7084324427007554584600) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377247941) (lf 1008905279020384308) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781959) (lf 17181016076) (lf 16577781959) (lf 16577781959))) (node (node (lf 92919001391241) (lf 95662746656814) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739125901) (lf 774706000950558750) (lf 130303739125901) (lf 130303739125901)) (node (lf 794641) (lf 1135019264605519944) (lf 794641) (lf 794641)) (node (lf 135805928259798) (lf 101165136543766) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 139277) (lf 1135019264605519939) (lf 139277) (lf 139277)) (node (lf 93091568025198314593222676) (lf 7527055300772736909352) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287348821) (lf 828747553654112278) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277077) (lf 15839461464) (lf 3277077) (lf 3277077))) (node (node (lf 31337759301641) (lf 810727102596153360) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564851) (lf 918828887084433452) (lf 1564851) (lf 1564851)) (node (lf 6376054863) (lf 17181769883) (lf 6376054863) (lf 6376054863)) (node (lf 3359067) (lf 1153056756886061112) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630814725) (lf 86866250981406) (lf 4630814725) (lf 4630814725)) (node (lf 127005338427527) (lf 810731500642664472) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575395639430) (lf 1008905279020580916) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127639757) (lf 7305649321597894688782) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1140957189) (lf 4832280611) (lf 1140957189) (lf 1140957189)) (node (lf 96218744414351) (lf 810734799177547806) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762089264516544363790356) (lf 963886874261880910) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056427) (lf 1044953870872805398) (lf 2056427) (lf 2056427))) (node (node (lf 1220629) (lf 1135030264486920288) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 963862685005824040) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441764505) (lf 16375832692) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178789) (lf 2097390) (lf 3178789) (lf 3178789))) (node (node (lf 119307280490633) (lf 7527136352371890192400) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107765) (lf 8265096202707324796972) (lf 8389107765) (lf 8389107765)) (node (lf 123709958095064) (lf 107761266884616) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375481) (lf 1108016363371151428) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1543626759) (lf 918826693899681832) (lf 1543626759) (lf 1543626759)) (node (lf 3825541129) (lf 8265006119719660945432) (lf 3825541129) (lf 3825541129)) (node (lf 1053954476615417994) (lf 123151745351734) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040902830) (lf 1099009160492515342) (lf 16040902830) (lf 16040902830))) (node (node (lf 7527046280383705464964) (lf 918839888039215168) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 385065) (lf 7896071241543333707806) (lf 385065) (lf 385065)) (node (lf 8117540287063797563540) (lf 1130538755527983112) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 210014640521278) (lf 101166210285606) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 954862087250813074) (lf 711647910793822224) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825655861) (lf 9298167911833444024360) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 1130512369261789222) (lf 1827027) (lf 1827027)) (node (lf 3375413) (lf 1044953871812329508) (lf 3375413) (lf 3375413))) (node (node (lf 1279072875734794252) (lf 954842291477528592) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4228309023) (lf 1135002771930923054) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1044942874816839688) (lf 1892515) (lf 1892515)) (node (lf 3473791) (lf 1153056757825585222) (lf 3473791) (lf 3473791)))) (node (node (node (lf 7305658333200028598407) (lf 94568939372588) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 8265105198911463276568) (lf 1400875) (lf 1400875)) (node (lf 5302181903) (lf 963875879145504832) (lf 5302181903) (lf 5302181903)) (node (lf 139104664576181) (lf 1062939681945321492) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 87420906365063) (lf 13086867528) (lf 87420906365063) (lf 87420906365063)) (node (lf 3691421747) (lf 9298113863140357341214) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748119) (lf 828747553117241358) (lf 119311441748119) (lf 119311441748119)) (node (lf 3416479) (lf 108864805060676) (lf 3416479) (lf 3416479))) (node (node (lf 118207768879251) (lf 774698305577123856) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703129) (lf 8264952087519248678956) (lf 106115288703129) (lf 106115288703129)) (node (lf 761941) (lf 138004548583492) (lf 761941) (lf 761941)) (node (lf 3547567) (lf 140753058971686) (lf 3547567) (lf 3547567))) (node (node (lf 417827) (lf 7526983234382605828120) (lf 417827) (lf 417827)) (node (lf 140750441922748) (lf 8265060175009817395246) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676933) (lf 130857454075912) (lf 15906676933) (lf 15906676933)) (node (lf 79170072240144) (lf 17181819116) (lf 79170072240144) (lf 79170072240144)))))) (node (node (node (node (node (lf 155659) (lf 1134996725959720976) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 6420223625954293252120) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 7896161322331974303790) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 1108016359344619528) (lf 1892455) (lf 1892455))) (node (node (lf 79791760533807327459983364) (lf 1008900880973979692) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611234443) (lf 756691602441043998) (lf 11611234443) (lf 11611234443)) (node (lf 647241) (lf 954868679756595264) (lf 647241) (lf 647241)) (node (lf 134705544077493) (lf 1044942875622146068) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 711647915559436422) (lf 123151745351747) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1089970077883973778) (lf 774711498508697640) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 135804250415255) (lf 10403086356) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178761) (lf 134153572876356) (lf 3178761) (lf 3178761))) (node (node (lf 118208171532423) (lf 8264916043329066860560) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716906541208) (lf 954857684640120876) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101305037) (lf 138004280164422) (lf 15101305037) (lf 15101305037)) (node (lf 3342661) (lf 9076689898154307928120) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 954846689523949592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 6641611576436974796824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276495052932) (lf 918833285130944564) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108541542568) (lf 6051198666989325418510) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 756688309946753156) (lf 1135002774548742190) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 846771849111306380) (lf 7895981169550786134046) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916691) (lf 1008922871206674504) (lf 14295916691) (lf 14295916691)) (node (lf 135805928259798) (lf 15973138454) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 9731948684) (lf 117653516173379) (lf 9731948684) (lf 9731948684)) (node (lf 103916265447589) (lf 810740295527727144) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401673) (lf 1130538756467507222) (lf 5973401673) (lf 5973401673)) (node (lf 3424537) (lf 1933544) (lf 3424537) (lf 3424537))) (node (node (lf 48932092846101) (lf 8264952072126085890064) (lf 48932092846101) (lf 48932092846101)) (node (lf 1466523) (lf 1135001672419442732) (lf 1466523) (lf 1466523)) (node (lf 778271) (lf 81372987424776) (lf 778271) (lf 778271)) (node (lf 3318163) (lf 9076689904751377694788) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 954852741804097566) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 9297969744653746339864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528713) (lf 9298167918430513791028) (lf 4899528713) (lf 4899528713)) (node (lf 130307497500845) (lf 1044936278149627918) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5167751181) (lf 5235040310) (lf 5167751181) (lf 5167751181)) (node (lf 855780147877691534) (lf 9297969747952281223198) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319301) (lf 9298167937122211463254) (lf 134704470319301) (lf 134704470319301)) (node (lf 1711436585662906428) (lf 91270471270436) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 5704687637) (lf 684626311821590544) (lf 5704687637) (lf 5704687637)) (node (lf 65424767508503) (lf 8265006128515753967656) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311374647448) (lf 828752501791981604) (lf 119311374647448) (lf 119311374647448)) (node (lf 3326245) (lf 9002758795676143108132) (lf 3326245) (lf 3326245))) (node (node (lf 972878684850667668) (lf 918813493921644560) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559213) (lf 810743595270570030) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 15973023752) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 9002983994349209714758) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 1134999476013858856) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160359) (lf 1008889885857742872) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886871693) (lf 123151745400886) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880243) (lf 91269397528596) (lf 16577880243) (lf 16577880243))) (node (node (lf 25840603766799) (lf 963875879145439267) (lf 25840603766799) (lf 25840603766799)) (node (lf 3020234769) (lf 963857187447832606) (lf 3020234769) (lf 3020234769)) (node (lf 1761367) (lf 10403020812) (lf 1761367) (lf 1761367)) (node (lf 141304157438144) (lf 135251071254566) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 30238247673875) (lf 9297870661063897497616) (lf 30238247673875) (lf 30238247673875)) (node (lf 3825655833) (lf 783720898397323308) (lf 3825655833) (lf 3825655833)) (node (lf 2056403) (lf 1107976778201088038) (lf 2056403) (lf 2056403)) (node (lf 3359031) (lf 1153056755543883812) (lf 3359031) (lf 3359031))) (node (node (lf 1288081174635470862) (lf 9298113855443775946768) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953575599) (lf 8265006131814288850990) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 1153029265873731592) (lf 1990819) (lf 1990819)) (node (lf 756694357259911184) (lf 140753059381336) (lf 756694357259911184) (lf 756694357259911184))))) (node (node (node (node (lf 1204357) (lf 774708756306296856) (lf 1204357) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 756688305114120216) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 9298122879135705120814) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 90169349013516) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760605869320014209028) (lf 95668450803758) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15771984011) (lf 756691604051656734) (lf 15771984011) (lf 15771984011)) (node (lf 6510190665) (lf 7896161332227578953792) (lf 6510190665) (lf 6510190665)) (node (lf 1103514964915290292) (lf 1071975468502810644) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 783713206178758790) (lf 138551552344136) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864357) (lf 7895981175048344272936) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571270) (lf 127553751908372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326217) (lf 15570878534) (lf 3326217) (lf 3326217))) (node (node (lf 963853893275631750) (lf 7527055287578597376016) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 417835) (lf 864785691287486508) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 1130538759688732742) (lf 16980353229) (lf 16980353229)) (node (lf 3293511) (lf 1099005864776204344) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 756694358199435294) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 7527055291976643887128) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 1008905279020531764) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638233256) (lf 15838855182) (lf 15638233256) (lf 15638233256))) (node (node (lf 13624254603) (lf 954862087988478004) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 783713201413275678) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 1135030259721961544) (lf 1744981) (lf 1744981)) (node (lf 7852466233) (lf 9076536757075279380502) (lf 7852466233) (lf 7852466233))) (node (node (lf 10134659219) (lf 138546787237955) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 810740297138339880) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288981) (lf 14496784472) (lf 6510288981) (lf 6510288981)) (node (lf 3490077) (lf 2097384) (lf 3490077) (lf 3490077))) (node (node (lf 84122774184073) (lf 918813493921497104) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150015983770) (lf 8265060173910305767468) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123160269340830) (lf 1071938084301602824) (lf 123160269340830) (lf 123160269340830)) (node (lf 3490145) (lf 9002983993249698086980) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221666949) (lf 1134996726899245086) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 83568118644760) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 963875879145439286) (lf 48933166948361) (lf 48933166948361)) (node (lf 1067481769849749676) (lf 1044953870335934478) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552835723) (lf 117653516083254) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071961176664227982) (lf 86866653528094) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771141) (lf 747682759421771784) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445872513900345000124) (lf 118758262374436) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 117110136283283) (lf 684626313432203280) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 963862685005971496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 127554355945508) (lf 761939) (lf 761939)) (node (lf 3260711) (lf 9076626836764408348708) (lf 3260711) (lf 3260711))) (node (node (lf 1302683) (lf 1008885487811231760) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 864786790262161454) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 9002749773083725561864) (lf 1925349) (lf 1925349)) (node (lf 3441021) (lf 130857454583878) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13355786375) (lf 810742501865848876) (lf 13355786375) (lf 13355786375)) (node (lf 128104447385737) (lf 9298077831044803428376) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472097464516) (lf 1135023662652096566) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7852679221) (lf 118757188632596) (lf 7852679221) (lf 7852679221))) (node (node (lf 43432789794827) (lf 1135012670153392192) (lf 43432789794827) (lf 43432789794827)) (node (lf 368657) (lf 7896125284738862252062) (lf 368657) (lf 368657)) (node (lf 65426915254295) (lf 882790748511567884) (lf 65426915254295) (lf 65426915254295)) (node (lf 3195139) (lf 118759604551736) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 7527028265980833103888) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339638497305) (lf 9297942734051098345516) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810525) (lf 130854233006136) (lf 1810525) (lf 1810525)) (node (lf 3391803) (lf 1044942876830105638) (lf 3391803) (lf 3391803))) (node (node (lf 999886538786652302) (lf 6198817661073102192664) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581121) (lf 954858784151896110) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 9002902895471056437256) (lf 7852564517) (lf 7852564517)) (node (lf 89619861782544) (lf 134156258181236) (lf 89619861782544) (lf 89619861782544))))) (node (node (node (node (lf 1204359) (lf 864780748853870616) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 9297915701458217795608) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 98961281433652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 15973056524) (lf 16577847527) (lf 16577847527))) (node (node (lf 84122371432581) (lf 107214061240366) (lf 84122371432581) (lf 84122371432581)) (node (lf 3020251149) (lf 9297915704756752678942) (lf 3020251149) (lf 3020251149)) (node (lf 794697) (lf 9298167925027583557696) (lf 794697) (lf 794697)) (node (lf 974903) (lf 1099008061383540756) (lf 974903) (lf 974903))) (node (node (lf 1140973577) (lf 954875276826345539) (lf 1140973577) (lf 1140973577)) (node (lf 93091568025198314593337380) (lf 783718697763455016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061472918) (lf 738675561106538518) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162383) (lf 135253218738246) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 9297942718657935556624) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548459) (lf 7896071249239915102252) (lf 1548459) (lf 1548459)) (node (lf 6510338127) (lf 16846258408) (lf 6510338127) (lf 6510338127)) (node (lf 3408215) (lf 1108016362565845048) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630618117) (lf 89620801306654) (lf 4630618117) (lf 4630618117)) (node (lf 96218610196615) (lf 9297942723055982067736) (lf 96218610196615) (lf 96218610196615)) (node (lf 117661100425350) (lf 9298077846437966217268) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040943819) (lf 6125057700878335901710) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 1135006073083625524) (lf 1155085) (lf 1155085)) (node (lf 3154436111) (lf 8264925058224903012382) (lf 3154436111) (lf 3154436111)) (node (lf 64327403610133) (lf 1135019264605536332) (lf 64327403610133) (lf 64327403610133)) (node (lf 206715971371064) (lf 1044936278686498838) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 14161207443) (lf 1135023662652096579) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 864783491727278120) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288921) (lf 1933467) (lf 6510288921) (lf 6510288921)) (node (lf 3440927) (lf 2097388) (lf 3440927) (lf 3440927))) (node (node (lf 119307280507017) (lf 1008885487811084304) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389140541) (lf 1008900880974069804) (lf 8389140541) (lf 8389140541)) (node (lf 141302345490649) (lf 90169080578056) (lf 141302345490649) (lf 141302345490649)) (node (lf 3285391) (lf 1108013064836268100) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 810740302842593320) (lf 1543577607) (lf 1543577607)) (node (lf 3825541157) (lf 864774696171208728) (lf 3825541157) (lf 3825541157)) (node (lf 15772262603) (lf 5235081270) (lf 15772262603) (lf 15772262603)) (node (lf 131407344877742) (lf 130857454125070) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 112711552835717) (lf 123158389325878) (lf 112711552835717) (lf 112711552835717)) (node (lf 385069) (lf 864777994706092062) (lf 385069) (lf 385069)) (node (lf 121510330671253) (lf 138004279656456) (lf 121510330671253) (lf 121510330671253)) (node (lf 25636552766) (lf 134151425392676) (lf 25636552766) (lf 25636552766))) (node (node (lf 117110136283269) (lf 6641539514444890226704) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558581) (lf 7896161319033439420456) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 882796796832153638) (lf 1810635) (lf 1810635)) (node (lf 3178801) (lf 7969885242734605287460) (lf 3178801) (lf 3178801))) (node (node (lf 156136825323532) (lf 7896125277042280857616) (lf 156136825323532) (lf 156136825323532)) (node (lf 4362592287) (lf 954858784151748654) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 1153012773199069192) (lf 1925351) (lf 1925351)) (node (lf 3383707) (lf 1108016363505369158) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 864785697394393132) (lf 11208417415) (lf 11208417415)) (node (lf 1044928033423917192) (lf 1134990677303214104) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854107422429315212) (lf 918839882200711232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852433461) (lf 134150351650836) (lf 7852433461) (lf 7852433461))) (node (node (lf 81605370723245044590043142) (lf 5235081251) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 532497) (lf 1008893184392675358) (lf 532497) (lf 532497)) (node (lf 103367511432038939215151126) (lf 698139315632504846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293443) (lf 134152767569976) (lf 3293443) (lf 3293443))) (node (node (lf 47832447049751) (lf 9297915697060171284496) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543129) (lf 810742496161595436) (lf 4362543129) (lf 4362543129)) (node (lf 794717) (lf 891820488761327684) (lf 794717) (lf 794717)) (node (lf 3408193) (lf 130857454321702) (lf 3408193) (lf 3408193))) (node (node (lf 303139) (lf 711652307632373784) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 918829986730311726) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241477) (lf 1071975467697504264) (lf 15638241477) (lf 15638241477)) (node (lf 107212047974416) (lf 140753864818804) (lf 107212047974416) (lf 107212047974416))))) (node (node (node (node (lf 1335435) (lf 107212584845336) (lf 1335435) (lf 1335435)) (node (lf 6641602578041397330052) (lf 7527046284777389129752) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111747289221) (lf 1135006070465806388) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 9076689873965052117004) (lf 16577781927) (lf 16577781927))) (node (node (lf 684626317392527492) (lf 954858789453594670) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915460010125) (lf 774706002158518302) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 117653516173384) (lf 1728595) (lf 1728595)) (node (lf 16577872102) (lf 108861718052886) (lf 16577872102) (lf 16577872102))) (node (node (lf 139273) (lf 116559171977294) (lf 139273) (lf 139273)) (node (lf 101716973740197) (lf 783718699374067752) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973401685) (lf 1130504671606538262) (lf 5973401685) (lf 5973401685)) (node (lf 3211543) (lf 15973679192) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346057) (lf 7527082309176361648144) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564843) (lf 94563235069996) (lf 1564843) (lf 1564843)) (node (lf 778327) (lf 16846274796) (lf 778327) (lf 778327)) (node (lf 3391835) (lf 1044943978355015748) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9463472261) (lf 107212987498526) (lf 9463472261) (lf 9463472261)) (node (lf 783718705347707014) (lf 7527082313574408159256) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4899528773) (lf 1135006070466002996) (lf 4899528773) (lf 4899528773)) (node (lf 139104127639725) (lf 7969732108252646506510) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3020038157) (lf 4832387126) (lf 3020038157) (lf 3020038157)) (node (lf 131403384971407) (lf 810734799580200990) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726248130400632852) (lf 1008923970718318670) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2072701) (lf 129757942562838) (lf 2072701) (lf 2072701))) (node (node (lf 5704425491) (lf 6198790635077291409424) (lf 5704425491) (lf 5704425491)) (node (lf 9002857885867424645268) (lf 1008898681950617640) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509721) (lf 16846340214) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195173) (lf 135256305746036) (lf 3195173) (lf 3195173))) (node (node (lf 119309428007061) (lf 864770298527350800) (lf 119309428007061) (lf 119309428007061)) (node (lf 499757) (lf 9298113870836938735660) (lf 499757) (lf 499757)) (node (lf 1153045214564942040) (lf 108860778528776) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424633) (lf 140753461870660) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2617368583) (lf 918841537642201128) (lf 2617368583) (lf 2617368583)) (node (lf 101716168335525) (lf 9298023787849274884120) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 138546787188790) (lf 1679437) (lf 1679437)) (node (lf 131407344877742) (lf 1108016359747272718) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918828891648401546) (lf 918839882200670272) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4362461201) (lf 8265006123018195828766) (lf 4362461201) (lf 4362461201)) (node (lf 9003002018649834406036) (lf 140754333794312) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141304224555201) (lf 108862791794726) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 7822230218758660702340) (lf 7526983229984559317008) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558569) (lf 6641611587432091074604) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827019) (lf 972868789379727398) (lf 1827019) (lf 1827019)) (node (lf 3391797) (lf 129757942677540) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 963849490866487312) (lf 1302559) (lf 1302559)) (node (lf 516151) (lf 864786790799114286) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 1062957273326321672) (lf 1990891) (lf 1990891)) (node (lf 3506559) (lf 129757943103576) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122313) (lf 954857689941966892) (lf 1122313) (lf 1122313)) (node (lf 3154485291) (lf 9298122867041077215256) (lf 3154485291) (lf 3154485291)) (node (lf 5302231113) (lf 1008911876090298432) (lf 5302231113) (lf 5302231113)) (node (lf 134706483601589) (lf 1153012774004375572) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 96216999387271) (lf 116553870278723) (lf 96216999387271) (lf 96216999387271)) (node (lf 3557187603) (lf 8265105202209998159902) (lf 3557187603) (lf 3557187603)) (node (lf 135804653084887) (lf 882790748645785614) (lf 135804653084887) (lf 135804653084887)) (node (lf 3449251) (lf 118760409858116) (lf 3449251) (lf 3449251))) (node (node (lf 87421443301511) (lf 7527046280379342618640) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973658265) (lf 864785690750533676) (lf 101716973658265) (lf 101716973658265)) (node (lf 8389369933) (lf 130855038312516) (lf 8389369933) (lf 8389369933)) (node (lf 3178821) (lf 1108016361357885478) (lf 3178821) (lf 3178821))) (node (node (lf 1351843) (lf 711652309242986520) (lf 1351843) (lf 1351843)) (node (lf 140750441922744) (lf 954858784151945262) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676901) (lf 1099005861554978824) (lf 15906676901) (lf 15906676901)) (node (lf 107212048023568) (lf 1108019664724607092) (lf 107212048023568) (lf 107212048023568)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 734173610880778264) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 6641584554839210524696) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 8265096203806836424750) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 140753461379080) (lf 7986798663) (lf 7986798663))) (node (node (lf 79791760605864921497911300) (lf 1008913530458210348) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15772000427) (lf 7084306415907579953182) (lf 15772000427) (lf 15772000427)) (node (lf 794703) (lf 963875879145553984) (lf 794703) (lf 794703)) (node (lf 1135041812513980628) (lf 1044943975133790228) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 783705509597364358) (lf 123158389325896) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1482805) (lf 7084324435803647606824) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 747682760227078164) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 135253084520516) (lf 3211529) (lf 3211529))) (node (node (lf 711652314142883974) (lf 783705503623921680) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105565532782744) (lf 963864884029079596) (lf 105565532782744) (lf 105565532782744)) (node (lf 16980386013) (lf 130855172530246) (lf 16980386013) (lf 16980386013)) (node (lf 3162439) (lf 1153030368606601272) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 1008913529116033048) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 783709901670432792) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 98961281581108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108541542568) (lf 1153002877996924942) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1006739467) (lf 98966985687092) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763674276) (lf 8264916051025648255006) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309215443) (lf 1135023662652096584) (lf 16309215443) (lf 16309215443)) (node (lf 7986913369) (lf 135249997512726) (lf 7986913369) (lf 7986913369))) (node (node (lf 9731948680) (lf 123151745400899) (lf 9731948680) (lf 9731948680)) (node (lf 103916265447573) (lf 7084360464600666636328) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106505241) (lf 11007123492) (lf 48934106505241) (lf 48934106505241)) (node (lf 3375389) (lf 1949928) (lf 3375389) (lf 3375389))) (node (node (lf 48932092846089) (lf 9297969740255699828752) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056371) (lf 918828887218683948) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 7231790284410349322248) (lf 15101321431) (lf 15101321431)) (node (lf 3375457) (lf 1153030369411907652) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074117765) (lf 954849988058832926) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 864774695634255896) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 105557948629046) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104127393965) (lf 1071957875913850894) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81000834017446539126980612) (lf 116559171977270) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664260774) (lf 864777994169139230) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 117112149942421) (lf 698134917183275016) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304224719085) (lf 101166076067876) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 83418980840614172431630340) (lf 7084234350616960499728) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 918826688061177896) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866687640) (lf 882795697320525860) (lf 123159866687640) (lf 123159866687640)) (node (lf 3162407) (lf 9076545771971115532324) (lf 3162407) (lf 3162407))) (node (node (lf 7969822186296669536392) (lf 79170072281104) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16980123837) (lf 810743595673223214) (lf 16980123837) (lf 16980123837)) (node (lf 827427) (lf 134149546344456) (lf 827427) (lf 827427)) (node (lf 3375485) (lf 9076770970644182138950) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9597689991) (lf 783720896249823267) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402121) (lf 1134990677303164952) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306960629957) (lf 138546787237942) (lf 130306960629957) (lf 130306960629957)) (node (lf 16309182643) (lf 101165002326036) (lf 16309182643) (lf 16309182643))) (node (node (lf 43432789811215) (lf 963875879145463872) (lf 43432789811215) (lf 43432789811215)) (node (lf 368681) (lf 1008893184392626206) (lf 368681) (lf 368681)) (node (lf 48934106587207) (lf 738675560435449868) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248813248) (lf 17181229094) (lf 17248813248) (lf 17248813248))) (node (node (lf 30238650343447) (lf 6641584550441164013584) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953542185) (lf 7822203208151649861676) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728667) (lf 1130538757541249062) (lf 1728667) (lf 1728667)) (node (lf 3408183) (lf 1044936279760240678) (lf 3408183) (lf 3408183))) (node (node (lf 10551960982613777367054) (lf 8265105194513416765456) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575583) (lf 9298023799943902789678) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 1044943974328483848) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 774708755769425936) (lf 1108016364713328728) (lf 774708755769425936) (lf 774708755769425936))))) (node (node (node (node (lf 1335429) (lf 783715955561054232) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 7527028270378879615000) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 9298167915131978907694) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 108861046964236) (lf 16577798375) (lf 16577798375))) (node (node (lf 84122371432583) (lf 864786796906020910) (lf 84122371432583) (lf 84122371432583)) (node (lf 8633859947400709554314) (lf 7822176178857304195102) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 630857) (lf 8265096213702441074752) (lf 630857) (lf 630857)) (node (lf 1135041811574325428) (lf 129757942546452) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1187857) (lf 112161125417036) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 8264916056523206393896) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191327264458147414166) (lf 130852286791700) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178765) (lf 15839313990) (lf 3178765) (lf 3178765))) (node (node (lf 963857191877664902) (lf 783705505234534416) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1414164371881738282) (lf 7527136367765052981292) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1135030266232471756) (lf 140754334302278) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3342663) (lf 1108013064030961720) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 774708756708950046) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 783709903281045528) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 1135006070465953844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 15973072910) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 1008905279020367907) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763625100) (lf 7527055295275178770462) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135158341) (lf 954875276826361932) (lf 64327135158341) (lf 64327135158341)) (node (lf 206716105818168) (lf 7305658333195195957270) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 12013707411) (lf 138551552344142) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 7822230227550390878248) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385289) (lf 16846094424) (lf 5973385289) (lf 5973385289)) (node (lf 3522845) (lf 1949932) (lf 3522845) (lf 3522845))) (node (node (lf 101715094462613) (lf 79170072133648) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548349) (lf 9298077842039919706156) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 82472499068936) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 1153040265016705092) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 1134993975838007326) (lf 13221798021) (lf 13221798021)) (node (lf 3825541159) (lf 963853888912801816) (lf 3825541159) (lf 3825541159)) (node (lf 5973286921) (lf 1008911876090232886) (lf 5973286921) (lf 5973286921)) (node (lf 1135037413930401964) (lf 1071975468100157454) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 95117487743109) (lf 117660831105078) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154485289) (lf 954849988058726430) (lf 3154485289) (lf 3154485289)) (node (lf 119311307415701) (lf 1130494775062216712) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445872513899808129212) (lf 15570599972) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99516071190661) (lf 8264825971336519286800) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104703966975552176150) (lf 1134999473396187176) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1558297154291384394) (lf 130852890828836) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3309863) (lf 7305793448880598712356) (lf 3309863) (lf 3309863))) (node (node (lf 1269907) (lf 1134986279256653840) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 95662343897134) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1153011673687425032) (lf 1990885) (lf 1990885)) (node (lf 3506557) (lf 1108013064970485830) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10134610055) (lf 94561624227875) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160329) (lf 954846689524039704) (lf 128105521160329) (lf 128105521160329)) (node (lf 990904631520952460) (lf 1008923970718318646) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389566549) (lf 15570468884) (lf 8389566549) (lf 8389566549))) (node (node (lf 43433863667727) (lf 112155286896675) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362412049) (lf 8265060166213724373022) (lf 4362412049) (lf 4362412049)) (node (lf 65426780905495) (lf 891797947766325260) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 15570763832) (lf 3219847) (lf 3219847))) (node (node (lf 30238650327059) (lf 7822176171160722800656) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825639465) (lf 810742494550982700) (lf 3825639465) (lf 3825639465)) (node (lf 6510321749) (lf 138004682702904) (lf 6510321749) (lf 6510321749)) (node (lf 3522875) (lf 1044943976341749798) (lf 3522875) (lf 3522875))) (node (node (lf 999903581552459926) (lf 6346391613663047041048) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047702584) (lf 963865983540854830) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 9076689871766028861448) (lf 6778560549) (lf 6778560549)) (node (lf 864780748316999696) (lf 135255904026742) (lf 864780748316999696) (lf 864780748316999696))))) (node (node (node (node (lf 1335431) (lf 864774695835664408) (lf 1335431) (lf 1335431)) (node (lf 99517145063557) (lf 6420241640352802766872) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 954862082686631988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 134149814779916) (lf 16040911047) (lf 16040911047))) (node (node (lf 92918464454789) (lf 918829992434565166) (lf 92918464454789) (lf 92918464454789)) (node (lf 3020201997) (lf 6420241643651337650206) (lf 3020201997) (lf 3020201997)) (node (lf 6510157841) (lf 112155421147208) (lf 6510157841) (lf 6510157841)) (node (lf 7986667575) (lf 140753327259668) (lf 7986667575) (lf 7986667575))) (node (node (lf 139279) (lf 1008918477656555596) (lf 139279) (lf 139279)) (node (lf 93091568025198314593337364) (lf 7084333443002902364200) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 747682760361295894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 17181491270) (lf 3244303) (lf 3244303))) (node (node (lf 31337759301653) (lf 810727101388193808) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548443) (lf 8265006130714777223212) (lf 1548443) (lf 1548443)) (node (lf 794719) (lf 15973810331) (lf 794719) (lf 794719)) (node (lf 3424599) (lf 9076897063737167347768) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483200005) (lf 864780749256523806) (lf 2483200005) (lf 2483200005)) (node (lf 127005338443943) (lf 810731499434704920) (lf 127005338443943) (lf 127005338443943)) (node (lf 126457193447558) (lf 954862082686828596) (lf 126457193447558) (lf 126457193447558)) (node (lf 15772246187) (lf 6789140487533087719438) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140957195) (lf 105557411676195) (lf 1140957195) (lf 1140957195)) (node (lf 25841409253391) (lf 9297942726354516951070) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 8265105227498765598796) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072827) (lf 1044942875756363798) (lf 2072827) (lf 2072827))) (node (node (lf 14161436819) (lf 1008923977362178134) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759956) (lf 92363809013800) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973286937) (lf 1949851) (lf 5973286937) (lf 5973286937)) (node (lf 3490079) (lf 16376512628) (lf 3490079) (lf 3490079))) (node (node (lf 119309428007063) (lf 1134986279256506384) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074925) (lf 1135001672419491884) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474265) (lf 91268592222216) (lf 141302345474265) (lf 141302345474265)) (node (lf 3482023) (lf 140753059217476) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 92369915920424) (lf 2617319431) (lf 2617319431)) (node (lf 2751766537) (lf 7527136356769936703512) (lf 2751766537) (lf 2751766537)) (node (lf 13758980235) (lf 116553870278710) (lf 13758980235) (lf 13758980235)) (node (lf 131407344877742) (lf 1108013061212389390) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 774698310208405636) (lf 138549404860470) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362461225) (lf 864777995108745246) (lf 4362461225) (lf 4362461225)) (node (lf 134704470204565) (lf 130852286693384) (lf 134704470204565) (lf 134704470204565)) (node (lf 210014640521278) (lf 135250937036836) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 810731505810817156) (lf 711647909585862672) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772813353) (lf 9298113868637915480104) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056413) (lf 1130511269750145062) (lf 2056413) (lf 2056413)) (node (lf 3211569) (lf 1044943976207532068) (lf 3211569) (lf 3211569))) (node (node (lf 156136825651220) (lf 8265060158517142978576) (lf 156136825651220) (lf 156136825651220)) (node (lf 532543) (lf 963865983540707374) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 1044936277746974728) (lf 1990887) (lf 1990887)) (node (lf 3408255) (lf 140753461887046) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13355901063) (lf 94568939323436) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468488) (lf 7896161310237346398232) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1062970472097415308) (lf 105558351347776) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727329169461) (lf 135249863294996) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87420906365067) (lf 10939383880) (lf 87420906365067) (lf 87420906365067)) (node (lf 11215908652483279650832) (lf 1134993975838097438) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 103367511432038939215052822) (lf 10403037198) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326211) (lf 135252279214136) (lf 3326211) (lf 3326211))) (node (node (lf 84023517546404981246148614) (lf 6420241635954756255760) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825541145) (lf 7822230229749414133804) (lf 3825541145) (lf 3825541145)) (node (lf 6241820749) (lf 127556503429188) (lf 6241820749) (lf 6241820749)) (node (lf 3506497) (lf 1099005863568244774) (lf 3506497) (lf 3506497))) (node (node (lf 319523) (lf 7084261376612771282968) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 7822338317239982850094) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 1153040260990173192) (lf 15638241445) (lf 15638241445)) (node (lf 918813493921341456) (lf 140753999036534) (lf 918813493921341456) (lf 918813493921341456))))) (node (node (node (node (lf 1597579) (lf 918817891968114712) (lf 1597579) (lf 1597579)) (node (lf 8412526040113757855906) (lf 774702704026288152) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026937276964839618) (lf 864790089333997620) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15503777959) (lf 129757942480908) (lf 15503777959) (lf 15503777959))) (node (node (lf 756683911430455428) (lf 1008901980485435427) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130304812884133) (lf 7527046288075924013086) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 123151745400904) (lf 5839167571) (lf 5839167571)) (node (lf 16577872086) (lf 118757322850326) (lf 16577872086) (lf 16577872086))) (node (node (lf 79724190736521) (lf 116553870327875) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740181) (lf 7895990182247599030312) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106603545) (lf 891797948437413910) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277079) (lf 134154915053656) (lf 3277079) (lf 3277079))) (node (node (lf 48932092846103) (lf 810727102998806544) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564827) (lf 954857684640268332) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 134156391768180) (lf 6376054815) (lf 6376054815)) (node (lf 3440987) (lf 1062958376864497732) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000343173) (lf 918823944785068062) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583082487970) (lf 810731501045317656) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 48933166964805) (lf 8265096207105371308084) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307900154029) (lf 1044925283033186318) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5167521805) (lf 13086818358) (lf 5167521805) (lf 5167521805)) (node (lf 105015105872015) (lf 7822230222052832739358) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311307530437) (lf 1135024762163740750) (lf 119311307530437) (lf 119311307530437)) (node (lf 208915598835804) (lf 1108013061749260310) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 3556974613) (lf 6346364587667236257808) (lf 3556974613) (lf 3556974613)) (node (lf 31339772796951) (lf 1134999473396039720) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709622493337) (lf 2097307) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227941) (lf 17181868148) (lf 3227941) (lf 3227941))) (node (node (lf 119309428007049) (lf 7822284257551779889168) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107757) (lf 8265105209906579554348) (lf 8389107757) (lf 8389107757)) (node (lf 140752589668572) (lf 118756383326216) (lf 140752589668572) (lf 140752589668572)) (node (lf 3449251) (lf 9076897070334237114436) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764852231) (lf 92364211773480) (lf 4764852231) (lf 4764852231)) (node (lf 92919941079177) (lf 83568118792216) (lf 92919941079177) (lf 92919941079177)) (node (lf 5167947789) (lf 963882476215304246) (lf 5167947789) (lf 5167947789)) (node (lf 16577896691) (lf 1153056754067488782) (lf 16577896691) (lf 16577896691))) (node (node (lf 918828891447050372) (lf 105558351282211) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 532527) (lf 918821190503039006) (lf 532527) (lf 532527)) (node (lf 9002984002601856041108) (lf 698136016963354636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249042656) (lf 15570616358) (lf 17249042656) (lf 17249042656))) (node (node (lf 954862087049461892) (lf 711647911196475408) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558553) (lf 783720896786710572) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056415) (lf 127554490163238) (lf 2056415) (lf 2056415)) (node (lf 3424565) (lf 1099005863434027044) (lf 3424565) (lf 3424565))) (node (node (lf 1288063580368977934) (lf 1008885487811280912) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4228243487) (lf 864786791201767470) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 1071964472581062664) (lf 1925315) (lf 1925315)) (node (lf 3539327) (lf 130857454731352) (lf 3539327) (lf 3539327)))) (node (node (node (lf 22541666230281) (lf 954857684640227372) (lf 22541666230281) (lf 22541666230281)) (node (lf 3154468875) (lf 9298167903037351002136) (lf 3154468875) (lf 3154468875)) (node (lf 6510207053) (lf 1135012667535720512) (lf 6510207053) (lf 6510207053)) (node (lf 139104664461525) (lf 1062950677061763092) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 96217938927759) (lf 116561319460936) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170899) (lf 9298122870339612098590) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 127553751859214) (lf 122610110881943) (lf 122610110881943)) (node (lf 3514795) (lf 15570862148) (lf 3514795) (lf 3514795))) (node (node (lf 118208171548823) (lf 774698305979777040) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288604825) (lf 94562832269356) (lf 106115288604825) (lf 106115288604825)) (node (lf 761933) (lf 1130538759554515012) (lf 761933) (lf 761933)) (node (lf 3195205) (lf 1044942878038065208) (lf 3195205) (lf 3195205))) (node (node (lf 1368227) (lf 7895918115857467949080) (lf 1368227) (lf 1368227)) (node (lf 140750441906360) (lf 963865983540903982) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547845) (lf 1108013060809736200) (lf 16443547845) (lf 16443547845)) (node (lf 1008885487810928656) (lf 140753999085686) (lf 1008885487810928656) (lf 1008885487810928656)))))) (node (node (node (node (node (lf 1106053) (lf 756694357796782104) (lf 1106053) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 756688303906160664) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1614019) (lf 9298113871936450363438) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 1153056753664835592) (lf 7986798631) (lf 7986798631))) (node (node (lf 79791760605869319544422404) (lf 1135001675037114412) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745452171) (lf 756691603649003550) (lf 11745452171) (lf 11745452171)) (node (lf 6510206993) (lf 1008911876090347584) (lf 6510206993) (lf 6510206993)) (node (lf 1135041812513980596) (lf 1153030366190682132) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 783713206245908618) (lf 138549404860488) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64325255864371) (lf 7527046293573482151976) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164759) (lf 828747553519894548) (lf 135804116164759) (lf 135804116164759)) (node (lf 3227913) (lf 17181474884) (lf 3227913) (lf 3227913))) (node (node (lf 7895918115861830975622) (lf 7084333429808762830864) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499763) (lf 1008900880973873196) (lf 499763) (lf 499763)) (node (lf 14832804045) (lf 138004682817606) (lf 14832804045) (lf 14832804045)) (node (lf 3211591) (lf 1044953873154506808) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 1134996726496591896) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 7084333434206809341976) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 954862082686779444) (lf 1630279) (lf 1630279)) (node (lf 128108541542568) (lf 6051207674188580175886) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9597722763) (lf 864790095440904244) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 783713200205316126) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 1008923970718318664) (lf 14430134419) (lf 14430134419)) (node (lf 7986913337) (lf 17181098006) (lf 7986913337) (lf 7986913337))) (node (node (lf 9731932296) (lf 123158389325902) (lf 9731932296) (lf 9731932296)) (node (lf 134702859493557) (lf 810740296735686696) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973401625) (lf 13154607172) (lf 5973401625) (lf 5973401625)) (node (lf 3391773) (lf 16376463476) (lf 3391773) (lf 3391773))) (node (node (lf 10330573028832560988180) (lf 864770297587744784) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1400987) (lf 7822338316140471222316) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 7305577260705321746440) (lf 15101321375) (lf 15101321375)) (node (lf 3408225) (lf 1044953873959813188) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 963859941058854942) (lf 13221601413) (lf 13221601413)) (node (lf 2751782949) (lf 83567715991576) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 105558351282230) (lf 5973286981) (lf 5973286981)) (node (lf 1135037413930598604) (lf 1044943974731137038) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 95117487743115) (lf 116553870237750) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071952929991475342) (lf 86866250874910) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007239381) (lf 10402988040) (lf 134705007239381) (lf 134705007239381)) (node (lf 141304224653533) (lf 107763145932836) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99516071190675) (lf 684626313029550096) (lf 99516071190675) (lf 99516071190675)) (node (lf 93694038668630720082395158) (lf 92364211814440) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159866671256) (lf 891802896575283236) (lf 123159866671256) (lf 123159866671256)) (node (lf 3211559) (lf 1153012775078117412) (lf 3211559) (lf 3211559))) (node (node (lf 972878684850667656) (lf 954842291477479440) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058221) (lf 7896017207143898185774) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 135249057988616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391869) (lf 1153040265150922822) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10134560903) (lf 783720904101576748) (lf 10134560903) (lf 10134560903)) (node (lf 101716168319113) (lf 918817892102406168) (lf 101716168319113) (lf 101716168319113)) (node (lf 121509793800333) (lf 963886874261880886) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056519836713138) (lf 107762072190996) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 43433863553039) (lf 1008911880586788928) (lf 43433863553039) (lf 43433863553039)) (node (lf 4362444817) (lf 1134993975838048286) (lf 4362444817) (lf 4362444817)) (node (lf 65426915254343) (lf 747682759690207244) (lf 65426915254343) (lf 65426915254343)) (node (lf 141304157438144) (lf 107764488110136) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 47830836387863) (lf 756683905859649552) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953542169) (lf 7895990184446622285868) (lf 35737953542169) (lf 35737953542169)) (node (lf 1663131) (lf 882806692436803640) (lf 1663131) (lf 1663131)) (node (lf 3424567) (lf 9076626837863919976486) (lf 3424567) (lf 3424567))) (node (node (lf 105014031999119) (lf 9298122862643030704144) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 918829986596061230) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 1062958372837965832) (lf 1876069) (lf 1876069)) (node (lf 783715955024183312) (lf 140753462034520) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 1597573) (lf 810737553325326360) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 756688305516773400) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 864790088797044788) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 118756651761676) (lf 15638257863) (lf 15638257863))) (node (node (lf 92918464454791) (lf 864786790463569966) (lf 92918464454791) (lf 92918464454791)) (node (lf 1417261) (lf 7895963155152276619294) (lf 1417261) (lf 1417261)) (node (lf 794701) (lf 8265105220901695832128) (lf 794701) (lf 794701)) (node (lf 2023543) (lf 140753058824212) (lf 2023543) (lf 2023543))) (node (node (lf 1140973581) (lf 112155421147203) (lf 1140973581) (lf 1140973581)) (node (lf 64324987297813) (lf 9297933724652820332584) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 138004682407956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195149) (lf 15973531718) (lf 3195149) (lf 3195149))) (node (node (lf 963857191810515078) (lf 7895990169053459496976) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564861) (lf 864785691690139692) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 127557845606488) (lf 1826911) (lf 1826911)) (node (lf 3375445) (lf 140753059119160) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 783715955963707422) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 7822203197156533583896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 7822338320538517733428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 134149948997646) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 1008905283517022260) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 7822203200455068467230) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 963882476215320652) (lf 64327403610181) (lf 64327403610181)) (node (lf 1693418338862694456) (lf 1044926383081701398) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14161191059) (lf 1008922877850550356) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 8264952085320225423400) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385241) (lf 1900699) (lf 5973385241) (lf 5973385241)) (node (lf 3359007) (lf 16376496244) (lf 3359007) (lf 3359007))) (node (node (lf 119307280507029) (lf 954842291477331984) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575925) (lf 954857684640317484) (lf 4362575925) (lf 4362575925)) (node (lf 6510321753) (lf 6124994647185017716744) (lf 6510321753) (lf 6510321753)) (node (lf 3539297) (lf 129757942939716) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7231862348606289805445) (lf 774711505823563816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2751782921) (lf 1008889885857595416) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 1135012667535654966) (lf 1663051) (lf 1663051)) (node (lf 1135037413527748780) (lf 1153040261392826382) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 112709673787525) (lf 123151745204259) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362461229) (lf 1008893184392478750) (lf 4362461229) (lf 4362461229)) (node (lf 134704738771093) (lf 882790748243132424) (lf 134704738771093) (lf 134704738771093)) (node (lf 9335178535360133824700) (lf 15839035428) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 117108257235077) (lf 9297843639466133225488) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407757334) (lf 8265060171711282511912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827037) (lf 1107975678689460260) (lf 1827037) (lf 1827037)) (node (lf 3326247) (lf 7969876235535350530084) (lf 3326247) (lf 3326247))) (node (node (lf 1269899) (lf 918813494055895056) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 918829986595913774) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 7305658325498614562824) (lf 1876163) (lf 1876163)) (node (lf 3539325) (lf 140753059233862) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11208351879) (lf 94568939175980) (lf 11208351879) (lf 11208351879)) (node (lf 828755251310133384) (lf 963853888912998424) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1062962225558880396) (lf 1135024762163740726) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389566517) (lf 15838904340) (lf 8389566517) (lf 8389566517))) (node (node (lf 81604190059559036492267526) (lf 112155286896707) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 532521) (lf 954849988058923038) (lf 532521) (lf 532521)) (node (lf 103367511432038939215151174) (lf 127553751842828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227907) (lf 15839199288) (lf 3227907) (lf 3227907))) (node (node (lf 47830836371475) (lf 7895963147455695224848) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825639449) (lf 810742495758942252) (lf 3825639449) (lf 3825639449)) (node (lf 6510321741) (lf 1130538758749208632) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 1044953871946547238) (lf 3350935) (lf 3350935))) (node (node (lf 999903581552459918) (lf 6420178589958019465240) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 141300197744825) (lf 1008901980485648430) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906709733) (lf 1153030365385375752) (lf 15906709733) (lf 15906709733)) (node (lf 89619861930000) (lf 17181819112) (lf 89619861930000) (lf 89619861930000))))) (node (node (node (node (lf 1597575) (lf 83567715835928) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 774702702415675416) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 963869282075590708) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 135249326424076) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001325701) (lf 95668451000366) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739125925) (lf 6641602572536254922782) (lf 130303739125925) (lf 130303739125925)) (node (lf 598033) (lf 954875276826345544) (lf 598033) (lf 598033)) (node (lf 7986667575) (lf 90170020102166) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 1008918479804039244) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025196665124454420) (lf 783718698971414568) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 1130494776001740822) (lf 1777753) (lf 1777753)) (node (lf 3178773) (lf 15571026008) (lf 3178773) (lf 3178773))) (node (node (lf 48929945346069) (lf 7084360451406527102992) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056381) (lf 9298023798844391161900) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 134155989114996) (lf 6510338079) (lf 6510338079)) (node (lf 3490135) (lf 1153055657374416952) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630683653) (lf 864777994370547742) (lf 4630683653) (lf 4630683653)) (node (lf 127004935774343) (lf 7084360455804573614104) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035945575395639430) (lf 963869282075787316) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 7231862345302922264590) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3020005387) (lf 105564055535670) (lf 3020005387) (lf 3020005387)) (node (lf 11142112669538808283150) (lf 7084360459103108497438) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102762974726248130400632900) (lf 9298167931624653324364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056435) (lf 1044943975268007958) (lf 2056435) (lf 2056435))) (node (node (lf 7748434236364146507923) (lf 1135024766928781398) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 954855485616865320) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509781) (lf 2056430) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522847) (lf 16510730358) (lf 3522847) (lf 3522847))) (node (node (lf 101715094446217) (lf 864770298124697616) (lf 101715094446217) (lf 101715094446217)) (node (lf 499765) (lf 7896161321232462676012) (lf 499765) (lf 499765)) (node (lf 1153045214564942040) (lf 101164197019656) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3252619) (lf 1099009164116394052) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764803079) (lf 864783498371137576) (lf 4764803079) (lf 4764803079)) (node (lf 31338833158153) (lf 864774696573861912) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772246155) (lf 117653516124214) (lf 15772246155) (lf 15772246155)) (node (lf 16040935598) (lf 140753058775054) (lf 16040935598) (lf 16040935598))) (node (node (lf 918813498284261508) (lf 105557948653632) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3154452497) (lf 7822284265248361283614) (lf 3154452497) (lf 3154452497)) (node (lf 9003002018649834406084) (lf 138004682309640) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 25636356158) (lf 17181212708) (lf 25636356158) (lf 25636356158))) (node (node (lf 954846693886673028) (lf 7084261372214724771856) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772813337) (lf 8265105207707556298792) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 891803996086911014) (lf 1810587) (lf 1810587)) (node (lf 3244337) (lf 1071965573971755044) (lf 3244337) (lf 3244337))) (node (node (lf 156136825651212) (lf 9298077826646756917264) (lf 156136825651212) (lf 156136825651212)) (node (lf 4228309039) (lf 1008901980485500974) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 9076626821371245559816) (lf 1892547) (lf 1892547)) (node (lf 3441023) (lf 9076897071433748742214) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13356032135) (lf 107213927022636) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279962452104) (lf 8265096191712208519192) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5302214727) (lf 954868679756546112) (lf 5302214727) (lf 5302214727)) (node (lf 139104664576213) (lf 17181081620) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 96216999387275) (lf 5235081283) (lf 96216999387275) (lf 96216999387275)) (node (lf 1466419) (lf 8265096195010743402526) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 738675560569667598) (lf 119311441748167) (lf 119311441748167)) (node (lf 3350935) (lf 17181376568) (lf 3350935) (lf 3350935))) (node (node (lf 87421443301523) (lf 7084324422609508073488) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288703145) (lf 7896017206044386557996) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369941) (lf 138004280148036) (lf 8389369941) (lf 8389369941)) (node (lf 3522881) (lf 1108013062823002150) (lf 3522881) (lf 3522881))) (node (node (lf 352291) (lf 711652308840333336) (lf 352291) (lf 352291)) (node (lf 1153027620231151800) (lf 7896125293534955274286) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 129757942448136) (lf 16443613413) (lf 16443613413)) (node (lf 918813493921603600) (lf 134156392431732) (lf 918813493921603600) (lf 918813493921603600))))) (node (node (node (node (lf 1335443) (lf 83568118751256) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 8264916047727113371672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 954875284410613892) (lf 864790089736650804) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266164902) (lf 140753058758668) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 756688309476966532) (lf 1008901984982138926) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739076749) (lf 774706002561171486) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 138546787237960) (lf 14430150867) (lf 14430150867)) (node (lf 135805928259798) (lf 15570485270) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 79724123619464) (lf 117653516173347) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322573477) (lf 8264925063722461151272) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288983) (lf 127553751924758) (lf 6510288983) (lf 6510288983)) (node (lf 3375385) (lf 135254426697816) (lf 3375385) (lf 3375385))) (node (node (lf 31337759285257) (lf 7822230214356251344912) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056383) (lf 963864884029227052) (lf 2056383) (lf 2056383)) (node (lf 778319) (lf 140753998405750) (lf 778319) (lf 778319)) (node (lf 3490139) (lf 1071965576119238724) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074084997) (lf 918821190502998046) (lf 11074084997) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 7896017195049270280216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 9298113875234985246772) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590605) (lf 1071946880797409294) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3020005381) (lf 112161125400630) (lf 3020005381) (lf 3020005381)) (node (lf 131403384938639) (lf 7896017198347805163550) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704738771155) (lf 1135030259721961550) (lf 134704738771155) (lf 134704738771155)) (node (lf 1711436585662906428) (lf 140753058840598) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 5704458261) (lf 6420151563962208682000) (lf 5704458261) (lf 5704458261)) (node (lf 31339772698647) (lf 864783492264230952) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866687700) (lf 2097403) (lf 123159866687700) (lf 123159866687700)) (node (lf 3260709) (lf 17181884534) (lf 3260709) (lf 3260709))) (node (node (lf 828746454143238280) (lf 7896071233846752313360) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1024061) (lf 9298122878036193493036) (lf 1024061) (lf 1024061)) (node (lf 140752589668568) (lf 15570370568) (lf 140752589668568) (lf 140752589668568)) (node (lf 3539321) (lf 1044953874094030918) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2617434119) (lf 1008898686447255592) (lf 2617434119) (lf 2617434119)) (node (lf 128104447402149) (lf 954846689523990552) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871749) (lf 1008918473160097846) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662547) (lf 82473304375316) (lf 16443662547) (lf 16443662547))) (node (node (lf 918828891648401540) (lf 105564055650368) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 385041) (lf 86866653675550) (lf 385041) (lf 385041)) (node (lf 9003002017000365523092) (lf 698139315498287116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249042624) (lf 15839051814) (lf 17249042624) (lf 17249042624))) (node (node (lf 954862087250813060) (lf 7895918111459421437968) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362543159) (lf 7084333445201925619756) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 130853025046566) (lf 1826971) (lf 1826971)) (node (lf 3506485) (lf 1108013062688784420) (lf 3506485) (lf 3506485))) (node (node (lf 1288081172555022350) (lf 1134986279256702992) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 516143) (lf 7822284274044454305838) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 9002893888271801679880) (lf 1925283) (lf 1925283)) (node (lf 734170311808974864) (lf 1099005866923688024) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 40133852274697) (lf 1008900880973791267) (lf 40133852274697) (lf 40133852274697)) (node (lf 7181033515) (lf 6420223629252828135454) (lf 7181033515) (lf 7181033515)) (node (lf 647245) (lf 918839882334961728) (lf 647245) (lf 647245)) (node (lf 139104664461493) (lf 1071957876316504084) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 96217938911371) (lf 117653516124227) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936883) (lf 9298167906335885885470) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 130852286742542) (lf 135804250415303) (lf 135804250415303)) (node (lf 3547567) (lf 15839297604) (lf 3547567) (lf 3547567))) (node (node (lf 118207768879239) (lf 7822194185559232315408) (lf 118207768879239) (lf 118207768879239)) (node (lf 105565532881064) (lf 918828887084285996) (lf 105565532881064) (lf 105565532881064)) (node (lf 1024093) (lf 140754334285892) (lf 1024093) (lf 1024093)) (node (lf 3227973) (lf 1153029269094957112) (lf 3227973) (lf 3227973))) (node (node (lf 1400995) (lf 8264852997332330070040) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 1008901980485697582) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 140753058725896) (lf 16443547813) (lf 16443547813)) (node (lf 1008895936393117712) (lf 1153056760912593012) (lf 1008895936393117712) (lf 1008895936393117712)))))))
set_option maxRecDepth 524288 in
private def p28527 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13e42b451778c9245d62ed86848a270ffc2f484af0829144628885590a2545ce03b90caa2e3127c287516f8cba17f42f2516d8bfa132c8885023880e408a8b5c60509da10ba384c7a30e1145a60d98067013d1ede2f886268e931d2438ac7b70e29459e00580070309459600381868863102421847b383ea04a40ca833f046205d43a5871d8f661c728b1c26d01410cee0388434866f0cec1c88336a2c316541f086d522bf402c0f0515d8b02456e2d285b8a15701dc855515982fa455e2d4850ea2ab17cc310418d831a39940d08eea831b067c0d28e6a831306340098188a2a73cf476b830f1ced45460fd80450435453e1ba8371146d1a363468e6b1dd6065474e468d8d1a39940ce8e5e8d1b068c0cb8e988d1304ac0aa464f8d1a1734344464d8c9e172c326514d8dbe16fa8a5c601044513162628568a29318b43295147814e03528a2c65d0d0d450e32e85fd0d0d45064fa89f106a627ca89fc12b030d1a862448499092232c206cc0a701b11a7634e85d50d4144f632286dca07b072c81e8568848707f430d82428b830f8c85d45bf8b82153c2df476d8fba0e343bc876ca2770d2c3eb87678f7a1d9a89cc5a70b71199e25086668207029c081513783fe0a0c011478580ae1e1289ad00906fa0552899c60b0ca144c61f183f2a25f0abc32a512d8c1210b6200842ca2571004031842ea2531a9c3528f86a24f012c0ab512583fa185c2f251238e8a1c0a4f1c1230141269613382a2933f278c4d2866d133d278e337867313c5448625e9110a23f021439dc73b223b1f0c38247578f6e1d5a3c2c401085a02143c287c10e05446e00980190205446614082c2a22f11e44e251158cde19b45965113896e1f2c3c8c7bd0f21444620380410845443e3058622a21b0d8c1b98c44a217001439c87c10dd144261b18ef48f8f07cc850820c8df31f1c37c87a70b611eee3e586af0df71bec3dd441387fe104a883c7c10f09441676e82471d9908260f98208a207019c04d51018c16188232fc6b70cbd43fe388873c8cbf197c2b44e098232045470450fd8d021b2a06fc1ed07ce195a06dc0db0012037a87dc3d902ca078287cc3dd01da078a87bc67d0cee179287ac6910da143ce1de86c08eeb1eac3d6877483db072c0f650f189e61b36851873287fb162c366415f8d6a1b2c366865d0bee17920acc1590016057a1fdc1fb007e17fc19582670441028e1fe838f07f50286051800701411bb6025841e8dd7001437686eaa1df18cc22c443980ea10e2876c6d721d71f443d247238f7a1c8a21cc4090a12186421c50e98be61072873c5f504be1892872c1fd04c6090221bc409086d134626184d10ad1395600c81869c87395472586a91c8510ce2048432a1c7101c0fd804d0045438624f85689a030a041514cff9a0233fc2b450df8c02013421047818f461e0286ec7c30e7510ce2808432a1b7183c86944378a0210da86cc12d07551d0e024832f02b51bde37b8742a1af008c058c1cf0161429605681028e5f429439750d5881210ca869c4090869187630a861d0589432e20490caa1a315fc2b98bc0a19f165c2d08bb2a183430439750cd8c5a1942865c61d0869432630d8240a18f07f412150c582620612861c12b030943063e987a4a17f05240a78022a17b176c34350bb85020b2285cc58709b142de2048438a16b102430e8438a16707f430e8242a163127c26f47118f6e1c4238cc7b30e311d8632e86848dff1bfc3b050af8d6a1b32856c7c30ef942ae30e8240a1531c9c3d350a7a02a1e9a852c7d30f891e5e3d68796a1471bec3ca50a18f021e8c3a0509f8b1611ca84ec3c320a9426e3ae87bd0e514266140903ea12f072c0e78102a12b19bc849c3b90d7d42463168648a11f0d441f9508d8eba1ef43e5508b8df61d9c1a550898c2641fc34d508785020b12842c60d0c41190e140864304260a92841c5f10d0e175431050818b921a6a315ceed0d563c5a314c6290b9218aa83fc5d50bb6194283ec5c90b96194283dc2f7062541e62cf86d6a0ef1bf43e650758f8a1b02839c6130d3541c63058628a0df167c83286d70d260f84563506d877640ca835c7d10f8941a63ea9067a02a4112832c59f0da1418e1e183f2a08b0edc82250618786417e1be83f2a00f0de4803505d83fe08041d5505b8b3e41661ea905307d9415e17989c4a0ab0a0415450538e561b5a828c6a70d4a3baa827c4550ad141361c982c4a0971ad41e586450d9d41263528f16a08f019404e800902051c063808763069541162bf866f0d7d410e81683eca0831dcc393c7c90e4d40fe10783c7054540f609981ec8eb71f243ad503b881610342b45039893a13ca81bc31b206140d60ea86bf027219a426d50338afe1b02818c281078e0eaa817c57f03a940b680a8772a0570be41a550298afe1afa813c151039140962f88620a04717f421150218e721d163e087448cb303b480746578cae174c32c410981ca403a083c107002204223bbc6ff0eed407e34986d2a03b167c3dac6930da11d463da8750a037168c36b50198256008a0f7c1cb03dd405e24f84daa02b1f243e350138ee240463e9872ea01f16841f086d7201b078c805c7db0e6b1eb439a47d18fa61f42804c377200f0f041f95005878e0a92395c7d10fa61dc237ec6fd0e55400e2b983b103a940062cb83d303c1) (ReplayFast.packedGroup 6 0x93623c8ec51d8609343a748f3837a23cc76484791d2e3b14761824d11e938ee1f281e89c1738a48ee87ad22dd23d619f916a8f5b38ec3d68e2891e70994034809c8f5b47743d681b91c7d1eb68ee8f4f0f5606f48b683371d9a468c74b8ec91cc23b147618ed308f20cfc1868c128f57477471f46f58f5a3d220b7ce291c163d3c7ab87ab037238ec8cc91dd1d8e3a5c052803308ba47141ff8059193623cc47a89c511f2024c04690d715be05bc76486e90dea1dec3c690f4a3cf170c2094e3ba3ba1c56764843b1d8d1bbe38a86ee8f573d5c8f38e3d0f5638ea8f6c4d923d7158423651e98ab616e28f3d1dd1eae1eac8b7cf4f1d2e3b24765847909d2326a3d5c7ab00d61e848b78f589eaf3d5c7144e3b9c763d3c71391911c7213a48cc812313911cde39b854ca3cb30948f28ec4a1af07ac2ac90d6a3cb39841868ed29eaf47747ab51178b4e07aa7abd1991eae048c88b51e3814a1baa88bd1171d91478626a9022a3bb01ac86a4f579eae38a28c8c06b0f413d5e7668f4f23ba0234048806b00d247840de91992322182c3068f56a3c347740358e3ea3bb3b348d18ecd0f4217cc7a791e1037a44048cc8123210a3d5a86bc1e903d60e641cd855b026e435a7abcec51d863d5c8ee84791359478676687a11c7d477e22a80b09a93351c6a48568a3bb0cfc1a08eaaa2fb117420950f58826170c2164f4f80ce43d4005818b22fa019c7a787a123ba43d28bec0671e9e1e8487a804100161eac0d9818a9c6f38e421d8e369e9f43d40058067031645f487a80411e9e47760499199138a38a48e2c4791d91466608a8e289e9f019c7a7517d80ce43527a7d0d51e9e3d528b7c4471ea143d603390f51d9a45bc1368ec4a2df027c0d88ec4a2d3147c2998a608e93185485b40f380b60acc117874901e543d603390d51d9a43d40d991691ea6026a8b5d12d22fa461a7a9ce291d92048c23c8f5308763b1c8cb8ecea1fb17bc31050f59d9a019c86a8ecb1c5238fc76484791936139c76a8f53168e43941268ec29ea70914132874e9e9f10ec7a8474f9c523b24761805d0c120acc3a7912c9e9b17e42104f418842137a71fcecb08823b223e9d1db0c120acc3a747c9a0fa44023e1d07f23891f062d381ee8f7b182c86647b188f238fa3a7c78d0e9e08ba3d6c24d1e8108fe30b823e8f571eac7a9843b1e9d1eae22384411e991e8e38c80048f43183c85b462b8c563c9a3cfc40722dd1e6e03191988ef310048b544178d6a43f2106c59b21e907ce0f9820c840f07cc103420b83e6082a208c3ff082108b61ff841683eb07d4116442f880210ba117c1f5045d1cde3bc87368e5b1de4396476b8f5a1daa3b7c7ad0f551bd63b786f48e171dbc38546f38f461bca3c5c7a30f151d763de875c8de31f24378438d8f920e323ccc7d30f311d8e3e987628e1f1f0c38746e98f821ba22e3c7b10b8d15363d0854c8f331e642a6476b8f3e1532378c79b0a990e363b5838c800b1bc400246ef8dde0012374c6e900091bce37980048deb1bd400251778d8a17dc8bb51db8c12018c23c842ca3b31854218515d8a6e45728b1c1bd22c5461e03191868677102419d514b83f6452a333c6b70ccd44b6031912ca1df102c87743fd8d6a0ff287cc5a121f11bb620386eca0c70f8c831443380ea10ca874c40721d1439e30890e6826f073409b428d83fe0a3211fc1fd047d11662058458844707ec111422183f6088210ec1fb0439087e0fd821e847707f411d441f880e107a212c407084918de35c86368d971ad436546c98d6a1b22181c201060512a620684a8843707ec10d41eb839607aa0f8c1cb03e107a60e581e88d9f1ad43675029877e40a2210c40708411076203841ca1cb01cc86450b380e6439203bc0772165437e20390dea097162c82551d780ba018c71951d5893e142a156c17700450a9e15383930559474e09c81c2a3a3186486951cf80d6473630a90d2a39718b432351978bf2465a8e4c261238f01a4120c1fd0c2e09023a7c76f0e9d47163098698a3870d0c2768c56847b07f430d823ca19307f486451c180ee42d2269c12f0ad1131626984c4882b0ffc20a423183ea08c23cec4cd0376150a3cac54d0f2a1ef43ce51bf80e242da8dec61b0d3146ee3178568a3731df404351b1836e46c221bc075086d46de26085688f67017c3d951b58b0e136a8d9c60f086b102403584348e271f0438951a1836a46828d8c03d013d46be2f99189899a46223b4c7d30ed20e328d6c60f22a946ae30686270b9a1a6a8d4c3c7067102262f78088a157197434d44e183fa42aa26ec4dd0aa213828d3c30d1281108e20384228f1310b407887150f1146961c982c2a34718441329190a32f101c8cb51a18a06062218ec325063a0eaa8cfc12902e910de3078436a33b175c2ec8022a3370abc082519988020d148b5918722fb45f43c55197808e11a4210446788ce11842b451958cc20eaa8c9c1fd048146462f986268117006406e40898c5a192a000c0890002022a8c7c3ff005a10528c6c60b0ca946262039188a2eb45d4323518b8e4e1cc288ec28907551df688e877c8c0f07d43038345046146260258422a30f07d43048230a1cb18448725185880e17cc211518388021814273842ea303001c00b85fd0996108a8bfd0ad0f0d45f63d1874ca2f7156c235517989fa)) (q (ReplayFast.packedGroup 6 0x4c3e2ff8222859708cc13742c785960e6c163530d813209da95dc59d257530461b4835f18214c2e07081e4a4ff1b54923836924fd4c2634892d08f271e4c983d01524994c16348849d08a215d43b586d4a607169429d85b8a60319bc3398ca4a5d3161497452ff87c60b1297ec57121294bee2538136a5f30f8c82f49c5890a271297bc3c50db60fe2970c5a307c21a5c97052f580de08ea25dc4bb0f95406e1f0901aa5e71b7405152f186fa2d22977c3dd20354bb62fd821ea4fb04e493e52eb87c6401a908c5f72422192a974c6db215d4b9e2bd86c0a48b1a4c92252e585220c4290ac66324294b8e1e092428f771eec81452e182e64b7e36c900b03c94b762fd821ca11b423418952338b0248ca96dc69324ba1b4a96cc21d0bfe17ec36752d786f2028a96ac7d120f143ce2bd90f2a5a70e2c1488312a5a3127428d84f28f7f150c37fc5a50b791bce37f87be89771e4425d45c78de6171a967c093024d4b361ea92958b364a52965c3d50da94b263e7924ca58f1e5c27952c5841e0bf419852c38fa24b062ca87b4a57f1a4c35752bd8b3a1f4495dc3e125294ae62c185b8a567033495952b78b420f8436b52b58c221882959c0c700454ac6107826ea55f034432291e8a55b17e4211525784f2495a955c675251d4aa63e287d1254f168c3da522f8aee1abc91786bea54b034409352a385f24a3a950c22506914a3e1dc928ea53f17f4210529d8d261b5492386aca537128c09b529981f60b0a94bc7770f7d4a5634886d4a5271f1484a5291854617ec110528f862a1d743e586bea51b0df404881c6a5170efc8195289841e4a14943c6c505494a161078332a5070f0c9215281893e143293fc6730d5d49f63348334a4f7089c1a4527985f21a4c11383490ece1f5c3da52778d2249d63498c56a4e7169429d85baa3d347a423852718af60efc360526f80de008a936c66d0cde309a935c2b1069149a6032810aa4cf0d8c34987b50cda14bc924522d84ce48b2932c0d10551498e2bb9094a4c31a4c1a5525f8d2e491617c9244a4bb0f7c1f08aaaa4b70f14921523787ce48da92cc3e1201a1b5292bc2030545495609e81d4a4a71f5480a90948c6b0aa4057863508b1494609c81d4a49f15dc33686bea49b19b4814524ba0d61afa924c6af248f1bec3eb476b8ed61f6a922c76d0db1490e1f183f89f8b148c7e2524187c60b2225fc4bf0ad148fe34b86d4a47b1a4c36a523b8ab2135a919c5a5246548e60a181d8a46f03f43e0523586fa028a919c5370b7548c607e82c8a45f1bec3e5522d807e027a915c099023d1e5e3cb87daa453186421a52278bfe0872912c7cb0df61aca911c3b9212a04f43e686fd03a9488622c85689d5b0a8c14286468bb717dc34385db0c8d373e024821a9b6317d410e4daf80ea4352030cead1b62018c0308dae9b633ab46e7805f1b613ab6029805500ae3ab290fc5ed233544fe0d5913ea43b17d490dc03f043d48660288111010140660369018a42f1824117511fa336045c88f5215825a0c0a3a1c4cf0e8546e603891cc8a2746e42895213824e25aa711c4b51c4508fe037823ea423176c34552018c0248028fec04923f9483e2d481ee8117022c0ae520d8cc20c0a905c04302b94826023841ea40f18040268424a1df02ac87752058ee60fb2901c5db0b961a2a900c04d08451cfe39f820aa3ff133437640d98bda104c104845b051e03628f0c04b23c147f613485f506530ca411051f7861647da8fdc07521b547e62f68412a3ef17ac105517d8bda45f28fac4530c6d47ce307833a8e7f1cfc0a251f1810a448c11751ef8c22189a8f2c069013d4716374870d0189440e0d99102a36f11745a251a780b640843d54e3980ca04740538e38a347019408e81b30135466e0188295041100de01b8309041546662ff8220a2df153c287516b81a211ba87ac151202d435e0bc8136a16b019c0d8809e9eaf0f8c8044f538ab216e27a7c60104413d261e183f31d8f0e6c1544e978c02087a720c03f043538fe035809c8e7f1c6439f447580820272237c46f0aa611d271ec019031538e630480630e8a466c1174e37857e185c863423f857e08fa264c4c9236d02a614c8631015138d62d886f10f4d38ce14485e49c531354212428d8ba6191a054c0a905191c4e30589e281df1c4c07749e38bde188a364c5850d911f4e1f183f68e9f160426c46ef80b61f4a126c58308d505be714874f00d205bc3778f4f02de09343a78ea900d242d44f18ec89c4f052c09b474f9c521d3c0b78f4f049a3a5c4f1c47913c62972711c5e908291d3e3a791911d91382e7058ae302ca315a705c16b02ce2b1a4f1cc9b02d6314a3a7ce291e9e0934754816f0e9e44144f1474fa3ba09348e282450e9d278e5058b4b02d62cd23d5c2b3045d09360b7824d0f5638cc03490b51c6e38f402088f584ca027a3d5c24d1c7a18a47a7824d1c4e05bc3d58e3d232238dc8d78e2322da390471c8609048a09b471a8337032a0c343d9842914791bbe132809f0076278a078c6ef01e1093612686291d9923ce02087158be61082126cf4f23ba3b340b787ab022a3d4c74b826d0e2a45b48d783371d8a39841268ed28f5b156c2de424d832a469a079c11501e505be7148e0b037a06e48ee87ad02de00ec7a78ecd11e602647648479049a18443db833723c9) (ReplayFast.packedGroup 6 0x15c3c2842d049e095412c878d19ce3394674870b23fa42cc0418cdf032633820c3d35511da000422e81871a661ef46bd41878242009c08d800108b64d544768d33074e07341ca81cf21c60a8c044848d1a9a361412a80570f0a170c88f41218002116c9aa88ed1a660e9c0e68395039e331422e8ccf21c60a8c0448cd4800334cc9aa88ed00021ef466a40019a664d5447685ef0002110c8808d8480034d5447680011a6617bc8808cf080034d544768d330ace0e9c1ca8557004e061c101917d0546000423680891af500062e28187072a0e9c10182a31732101c1ca83a704060a8c08d81cd039e000401181270fc900061ca83a704060a8c12a802702364d54025841b12f22e7409084111a1204fc0a180010e76081a208c255004e015c88f80850b861c1486e8207212e050c6828e371a19061e9aa88ed1a66061c2f78d94830f1714013811b1a664d5447685ef0ace07342ab81cf21c611b40c38411048a097c1348d571ad2015404287050e0e1c3c3ab87b7085d10465a2824f23de355a0c3c1cf039a438c2e2802702364d544768057030e1e1c3c690ad0e1e1c2c3db80850106091412782590322181420884ab027e4d443bc46059af6181467d477999a2341411f8cf2830f015c2b38557039e0734871846d0b8a009c08d935511da34cc0c38259010a1c14383870f0eae1edc3bc842f84be07ec0e681cf085e18b430580890caa084410782af004622a41b482f48ef3159c2ab846d1a664d5447685ef12d604849a386228c0b08fc6a9418780ae073c0e690e3004e1de43bf818710b61814896842d23ce354a302c4790e2610be2b383a70abe0e742ab8565039e072c1628cfe830f47f402b87830e160214041824f160e06440e681cb1a0a064c0d08d151ab646840c38d6309c618142174b078ef2216e2f791ee8eff015c013885b049e35445948705010633243bf8711160d33260c881cf039a438c6b381cb082610442e184ab085e4d442718d07030e064c68c4b298e1e2c1e3db8cf9047e35aa42dc1cf039a438c6b381fb010a2c1c42d8705004642b402482170822341c0a18b288ef3015c122825f04d235448ed8609212e33e22e2c0271a664d5447685ef0ace07342ab81cf051e0a5468e87050e0642b48838d1f0ef2438c2368089199209a46b480570b8933260e781cd21c635ec6688d6b1c464ccc6ce47798ace157c2ab85651a92350c02b8cc904c642cc8648d130ef2353a664c0571992362268fcd1d0e0a0a540138d3326aa23b42f78d1f1ae617146cad1011a9936266a091db0c12425c67b45c5880242b414780270ace07342ab81cf21c611b40448d7b082617142f48d9d264a36546864d73a15a0a5414781cd039e351c8718d7307fe104c2e285e91b124c946848d95816e4d8268fc25902364d544768567039a155c0e7805700aa355c6a390e304be11b49094d1d852a0a3c08d935511da347c02b805500a6355c6a38d1d04be47c485980491ad2342412c819f0001347e013811b05ca0212668cd4d1ad647f468648ed8ace07342ab81cf039633bc6688d81004e046c221840100ae4d7c6ca82951a9607ec871846d1aea23b447880b70046012468593610e0a020c0c881931a3d4d8685686eb027610426caccef19a2360408d935f00ae110c0138567039a155c0e78d951a9607ec871846d1aea2e6447880230092085c6858c23027a050c041877d8efa10426cad35f00ae110c01381cf03960954042911f1b2a1c142e1870f0f6e33f484b810b057e35729afc0570886009c0e681cf08ba35d48718d4b04aa447c2e1847f0f094d5686d8d2ea2fb11248be9354a6bb11b4325517da14245f29adc2951731347e8b38d1ea67f0b1499f4ceb804e00b467546258c2218929acc60f0c4125de9ac82dd05a625da85ed0bd0c914d664ba82e9130d43fe87f80c48c4b098c31253578056009c672535584aa487a992c04926494d4e085811ea25f44bc117442f80ae10ba9a8c1cd0092055a9a7c04902b94d363169124a697085c151534984a20694043519d839a073c8ce5347874e0e740e781cb0c161844162810aa68b046422e897a9c13014c0c980808f6f029408780c48def09b43144025804a025408c897a804b1edc01f8025160e4cec11f8e09143604f409f822d0f061bdc0f98d4a9c13024c704897a8f6f010401f803d268e182c9a287b6a68f0e542ab83a30aca0ce426f8b7102862e9a9a2c03d007e0e541d1809704da286c198813d16e14d0e3059154a683165c98c519f80a6064c8cf4cff821633fa6afd3410566357a9a0c5670abe155c2b28cfea67f073c0e5810aa3e307340e7933ea12f073c0e5810b212e0abc08691f0a67f087c0fd85cf00454cde2eb9336a67b17642ef865099970f4c1f64cc99992091c12a8cca999335041278cc8a677352c1238d5ca67317642e88620a66f1774328533582ce077a20bc5890792105a999c32b04394cc606181d6a65f17e42fb84d6a65b1ae43198568a65715cc92a53298302060c01153278b2a15cc3785325865e4c3a33fc287059119e633c867f0bc94c8e2ca92c121d616c2990c5d50b921a2a98fc5a902fa07aa98ec5a902fa07b298dc573262e42a42d8531983c6430686085b0a62f0eec05d81d6a62b0f943725313811e0492877d0ef0ad14a661c9838f04664a62988c099024d))) (q (q (ReplayFast.packedGroup 6 0x40de0e481c300ce027274bc1cd05fa40c271bc57f077e388c0ea4d69820235a2719c66d0a5e48ba714c0e5190d388e83b90289c13117c62f4d9d8d0a0cd26cacacf18c616846ca4d978d0a0cda6cacacf1aa6078a6c7c37306be293a6c4c37106be2cea6c2c33719ca13726c0c37106e628426bdc3d107a62aca6bad32903d9355e1d08393074e355a6b9ca7902e627fa6b5c3a107260cca6b4c0ff0045359e0f6903d0315358e5278c6d02ce2b3a6afc333066a012410f4d5d85fa008a302c6050671356e1628d4f0591355e82e8e330755354e63180e5159d35461e983cf159d35361e88d4c9a9f01bc8c94d4d879e2f5a6a5c2ff0755352607181e29a8f17342e4869e9a530f1c6944d4588be2d3a6a1c281078e1c3c81b82a29a8303942d081e29a6b085c1534d29854a349e18d83aa9a4b0a148fa4d1f8eee0fb268ec3d303c534660b281dc9a2b0a1431b4d1382e616740f0446b8ac211aa686c15109b9342e2bf931685570e841554d0985020a92683c255223d34161ed929c83eb01540fa4cff80aa4d2267ec3b525a533ee2c292ae99f30f7c36b47838bd61e0a67bc0fb262533d62ce933499e700a47044cf18b464962677c3b724a933b61e3928499d704c40c547ab8a6245a202dc05b0f5533461dd8cd0962f168c58b498b87b6262a232c3bf08c933a601c91f899cf018c90b47c180ce44fa3c6c3e50f810c86190878c8f1317f43c44ce5809a3a5a671c3c525d13386135921c99bf01348a54cd587c240443e88cd499bb0f9498e4cd58b462c5c0f0868f02c2143a668c57d2661333e2d3853d0b7533262be83ed20824cc2662c573076e14cc2d890a926552d1686f919705452ca63e28b198fa2406a58bc3e10da92c1e1df857f0e4e40540ea927d2051270e2bb813f077e07524c5c59b247d0d0e2d190110fa207841a186d488bf15f422f49898b2a16c24bcc7a50b6125d62c8896b8ae616c2476d0f103c122a61cd838f0549020e052802f010522462ce816703c121d62d890eb0da9216e1d08391041e0a923d8c2c50592029c93747a38766493a232c57f03ad0ff632283fc88bf02f40eb434f88be11942b4434d869e0e241a6408b8086022a3c6c12d24191e260258e28882b00e42f684148f0f019c09581ab031513fe27f869c8f0b17dc8ba4783861e082a3bfc06d02151de61be826e8eaf0344323473f8c12018c3a2912e8e7700e42f682088e1f34cc69787bd1a6900de2f680368e17183c87e47078222021232ac2af2291181602285fb053e087a2e2c2451a5e1c4c69a45c38076027a217c42f1b01157e2f5830f0e7d07d612782b303320cfc90c912303e911ee02180d4885b092c04244118a7610c21d1c5a303c5081e80983ec830f168c953900b21f5020e3d1814480670004671810f022e33d40328cc6804b00e42f68187243d00062b385570002020c0fe847b08da0e9c0e68395039e338c012824504ca097415180330812008c04a8d751a960a549a240339aea352c6c0845d00660a542f682090876061e8508412804b34cc04185670aae00040fe847b08da061c389823f19c60e9c0e68395039e35d422e82070812008c01f803d0546352c68582950bda0092103ccfd08f635d46c0843b08f232520c3c18719de000404183a304ba081c2b380010106155c0fe847b08da061c1d18395074e097415190cb08210e8e0008083074600fc8ce9192874700040418187074607f423d83a7072a0a8c86585670aae11b4208ccf11af611745cc843b1b010e8e14783a3007e47c21d1ccef040f0a546a6418781061844000826513c634ca041c083040e020c0c391b91a51020e1d38d33073a0b0c0418d5f024233f41598d5c824318b48c6408388220e741d382c3030e0e5409082a301061764433829521a6351a041c41102320e741d382c3030e0e5409082a3000207340e7808300460e8c99d842d052a352a216c975012a2c021d1c5670abe155c2b283a321b610b223dc1cd039e101c0208022885b355c1238d4888230e741d382c3030e04840008ced19ce33746728247022a0acc1d1919d21a50e8e2b38557008211b41d1898b131a11ec4c443a3812a2c6c58b847b1631061e0908001074e07341ce81cf030e0e8c161841119ce33746728247022a11e41598b1b112e263404a802288230e741d383a30586159c0c3839502420a8c0008557085a170c236841108ba4d6c08c8d4123ae33dc3048479014a0acc3c445c3873a0e9c161842d039a073c020919d0046177c448865b1abd10b60e681cf08761044020919d0046177c32a8d5f10ce225c14a87b08823351467d8d53052a11e41598b628747061c1ca83a702420a8c0008d330ace155c6718411074611b4216842f887635d2216d33b023210b42178095236e349a217c9c3018625e2216c1cd039e10b401143a3839a073c0208023074610b643a82951a490e8e1ca83a308824ab46a58d8f0996133414a8d971a160ce4187886a882334cc2f793470c41081e1d3839d267d061e1ca83a702420a8c69985670aae101c2e785dd26b904860e781cd21c6159c2ab846d03f6000401f80230106338c0e781cd03f600fc01190e31a4e117421d88f0810710246944001800204840c3847f0105061e0e681cf26ae438c675408382424d540c38ced0886046c69988ed0106180c8668cf08107) (ReplayFast.packedGroup 6 0x4f40e887250e521da43ae92e4a4bf0f5c2cd925ea5ab00fc9874e238086451a3ddce231a922de45c3866f06b24f5466e8bbd0d2a1eec2918ba0a2770f6c34b913b1315388e6a48e2325a94fde1b78359149d4b5660c92d5187142f62fb90bca7ab35245c38b79143e0edc9ea813d05f219bc84d5395a72a2c329fac28120aa0a9402285f504414fce8228ac0a7e340cc9f7c7d520354fb66a48b791582342c1f087252022350461c53eb84060c4a9f4c72d0f9e42529f3d04520d64a529f2c72d0f9e4112186c727202a40bc1869028a7c74e5c82253d58afe4f529f0cbb30b3e1b629cacb591a922cbc3379394a7bf0edc2bc814303a94aae2bf814325554f767118b94a7b71dcc9ecc3cf07d94f5e17c87d50fae1d6c3b386fb062a0d2c0cb86aea7ab33bc6858a1ea7a700f40aa53d1a67e41dc9734d1387b2344a711c66f1c454f3e2e48686a0eb0efc2bf9074a79b15fc9e5d253254d4f260988302a78f1c9c0ea4f4f809a3d3a9e2c5f10d0d0d969e28c1906ca31329e2c35506b6308284dd09b06294a3e2bf928e8d8715fc1df86c308c94e8e15482a5008a46629bec55b08d94cd634993349a9335249be93a2845708ac3b8537d9a924df41bb9392a7874a9c57953c187aa41e29dfc52f034d4ef600381569abf0f246af86cea24b4cdc89253bb803a003c06a434387b60d0c39253b98b460f840f053b787921a042c486cea76b0f841a143a387c20e8a9d9c3611a094ec61738c92a75b106c0a990b89b1f363c9d652d59a164b54392522f843e00fc1984a7794ee14d42978ca294ef29dc2968a629b1f363c91753af8be21a142ea8622a75b363c626501387da404c8fe537da6fa4eae1e09130a753193479953a78bea17c419b53a5949e407453853a385e60bac5ca53a187aa167c1f6872b0f692bee0b5816515f54e7e0ff81fd0589403680d83e10b46403210fc3312706087a9ced07915e5447635c911ca737174c3245399a72201cc1615397a5aa1f126a5c6b71a954e567118b58a7270bc41758b0ca7230b2412082c2a1c3161c870510b800e04120b4c16902c6442a9c7c65d21021a129c6c49f232e137a9c5c6931de94e263cb84eea70f1ccc39181a6922b245448b8022a70b3bd466e869ca7070cc42ff83349abf0ccc2fd8d5ea7031f6c36c537f84e209dc03490c6a6fb0b7c6a482eb16d14d1e9a38ab28b8f1f6c39a889084571f4458b4229845608a42e3537b8faa4c5a03ec37500fa06a29bcc7d10da54dde83c8bb2a6eb40b4814537385e62e541688be2a4fb04fc93e53718c321a6a9b7caa5247e2da2279c695093a146c0b984f2a6db1bf43ed4e239c46342a9b5c3e5200d1b0e39686c2a6d302ec5e053678a9e136292cd2591dd90b5e9b382d105ae2c329b3cb1f05c62da29abd07917fd4a762cf8c86a0171b9420b4d49a0164a743228d4905e64d9a94ec3c726ae083c684929ca08341041f6529d85e6352494e536789223202476c59d11d94d9637290aea6bf15e49af53638d5a12cc35852578166495a9b0c57907624d7e09f81d4a6bb41e4643535b80ca01a416153579a924d5617982f116854a261b086931dea1a6c3068eec863f0e8418f82a49b0336045a1837514b135261e3900b1a920ddc1f98377078e0e641cd9289014535268058d4926a20f8c14085570c8a0bc42488b4e8aaf1ad41e38d29054a155c19586cea6a30bc416f8b1ea6931f4498bc3d7203d0c6e1e3831b262d352683183c7243e35229a3c10917fd4d16008823a9a930bc46a452d3817a074a805c2f320164b4c1f183e71c532b6c62686931c5233c299fc3bf08bd4b4e17992d325394cc61df902ea5a7402c1f292f306f20ddc99882d717ae2acc0c38a30a0170bcc969900b267e0f6c626533f990e4ccc83c515f87c2168c8af901aa6773b941a08ef6a66b1a446364d53959e318c6a9900ea5ab0f6c96a5333a0661f5272ece5d0222381a998ca911422061c59d50e3877e438a361c7cf0d854c5e14b83aaa62707b403681eea5d31f143e8898aa5a70f1c397c6dd07f11af639786bca5931a1419952af8d2633c294ec2df17c54a16306869aa4fb0efc817872d259149be0a88539038512a625485689b6b16741f0898b02e6457a6d9cdb304ae09447614db39b6a09246d952599dba09446df4d49963e2cec54883d71a9149563498f3ea47f0f746a45033877e40ca917c36314b1402e1798c9320160ddc1788b58a017402c1798c9320c62d6416b8c0ca43f0f941f951c78592471c161521d80d2464a805d00b242f2bfc638869319e2039465f500b85e6324c1f290089a933524805901aa073166c67c451d8a3a40e2909c165069501fe03f8535035147f62d190faa3f3001c11d423d847a01dc11d80730a2147c61e7835d07d947be1c28ef6a3cf0e8419c51db87661afa8ebc6571e7146de059903e8a9315240eb51a18b3e2ffa8c6c17d038545f611a82c485570f1c1558330a2eb083c153516987924a228a5d18b08bd057e81d815ea2931b9477b513f967640745a8512f80ca01b40e05123836a07b22a4c5490da9447e68f87dca20f35045d950f18aa2158423950eb84023572864c3d52191438e2bf86c120ee1192866c399066140ce80a9032a1971ae414283aa9a93168c6a450c98f8a1f3c1a18d1e855b05ec15650a180ca027284bc1772535)) (q (ReplayFast.packedGroup 6 0x34c07f82291c52043c5608c1907620a6c9ec410f87aa0ebc1f687710ee61c9c3e8901108be043c6a093c31b29043e1e5828115da19148258d09055219a410180b30a9103fe32e80d31a92043c1f0822901fe310c6108c19077e0fb414dc72b254d03fe6a48229021e0f8414d83af07da1dc43b990110fa21c9c58b869301fd0a6e64993cd189908a614d822918410a6e1b483591899043e5608adb20ce2bfc1db83d507da40b49f940ff959e03fc08783a284270f8480940ff88ca31c2069c0b501a60f2c1a383e70cba3524371875f05361a8c37183e7050203fc85d82c322ae08d412e907f0d361a4c6a940ff8422084c37183e701fe455c15f9087266e41fc321475f868e02d432e80d307961b8c685875f02323862351c6a322ad0afe37182bf1e71354e70381171c41342e37183e70502352485d82c320fa41fc8ab868720e6342c1308e5c9a1735243498f991ec63ffc1af830b18411d7e05a80d3068e084c32e83cb0dc60f9c6a480ff22ae342c843933720fe1a8c3af86428d471a8c1c04d0b868e0afc32e80b501a60f2c473c6e31e711a8e92a86a1a63a1a72321cee51dee4cec19f8f3f1d4e184c99486a284270f9c2ec85df0ca24e7a069c0b5068e034c82a82130c8a1a82109c0b5068e0a04069905507ce423c6a480b5068e197414080d3054608440fd902f07ce072c6b4887f042645f48434213842607ec68586a081a702d4069865d0dca0ff435040d38cba0d1c1f380b50502354c684908f1a12352481781cb07ce1b8447382810d42455c32180d30c7a35a443f8d0b0bca421c30992549aa702d41a3865d0dc20f9c1408d5321760b0c12e907f20e6455c72ec6931cb9354e05a82111a920d1c32e810d03960f9c473902f0502354c6b4908710fe45f6839865d0dc249548abc2f31899423e85d82c30c5a08d4328502f916223a449c88d31c130edc1ea903306a648126a9c10101fe0f9c0e582810426084406b802310fe342a473c2f311cd342e1408235057e179431e91f490ff1adc18083aa8ebf084401d826e8cbb0d1c05a865d0786490c1f18d490dba342c1db875f10fe2c6439280b91c1121fe1db8acf15da0f6c349938508bd1d7e1db86452096415468486690166080c2a480b91aa515261db8acf07b60be41ac869306261d643af87d10dfa152232ecd49016a0d1c43f86a10786072c1f182810d6a0eac17b92f90c86191482590551a1219a433080b304061a2c8478a41187240bc3eb86fb1832197490683630d2604c4251919b0d5e310428b9156a11f0f0c97c83b7211e1d643af87d10dfa074409e93a4a11f0edc1f1908f062521fe6a4887f188641d43e88c39205f407460c487f87864be443f8489076e29c409e902f197d21fe1e192f90e4a1f448be859f0f6a21fa8bed17d197d4b9636e9282a3430ebc3384347868e407e16f9346868f407c05a92e51a920d1c8d082db179146861d782db17ae0d4c34993d90ee21f448d092ca868f0f2c1a38d4917c6308462683b705f20d649a487250eb2117c6408645209619a41898203054a09e43b6935ca5cb407c6a492e526e64dbc5e45373a03e0b6c972d2e517c54dbe606935787624f52972cd491842324c1db90450afe4a843e287cd191a1f4437e903908be40bc6778c8f190204e452c849f0a72161c26d84d92286456296ac3b925cd4a869ef907724c50c361df830c9a3f0d9c8208cee861b1f543ee830d1a3d485e0fd81fd04e1407e05a8d490786407c5978b1f076e0f7c90b8b5916760be49a48725262e35143ea864520960e3413c93a2a42f352480f8b2f16762c7c90b9044a03f352480f82df1791407e05a83c320be407c9fb86a1068e02d48258669076e0b7c5eb8a3117fe1a4c9eb901ca137050c84d52238422034c153521f8076035a80fc6dd203d417e1f2905ea42f4d243e2519b82d644ea8bec57f244629c280fc0b511070f941e183f890ff31c452782258afe488a05ac2eb016a0892338c3d526d108965ca83d51a922de41db8b8725ca1a4c1f687710fa24f820b4c77102c71f4494a40b98d26407a05ac2eb044a058c5868b8707b635245bc82f9078a0edc441887f25f2287c09e83570d264ddc3ea87d727ae1c9c3ad87670ce20744188834b233602d405c81688cbb197434d907322f9441e13892d504e9419e1b48adaa03f0f6c1ac82f90b462c5c67892450fae038413c876725420b0a685cac1021230e23ddc69d0c3d058e0b182eb26dd19ae0a1867306290b5e30785e482c7058c9b9427f8cd24faa114c35f1831058e11282d7161a2da41ef8d4916f20edc441887f0f760d441be8a1f170e04f417c901f0d261f543eb93d70e4e0e343b3866b0ce2074413e827f06920d2c05c816304510b5e16b80bb077608941e28d49068e0b445e4921f06fa28c409e81d10e4a1f449ab47bb878a487a1a3c3df07b62f5a112c7bb242e08943dd8aa5170e35245bc83d920ce1cc488342258f76342c9f293ec83bb0f643b19011068e077411280e105851eee3dd93dd27622f029eec7bb1a924f7461082e716f14f761df93dd27ab0f549cad0670ee64da61b483eca5cb2e1c1a98b94861b0efc18644a18946128418147bba72a35243dd936918860edc638869307b64b941be8a7d027a07449c2d3790e494b9663883db0d26310c1ac938518860be41db8bc114fa) (ReplayFast.packedGroup 6 0x3c0a66dc4d9253e136a64ac48f090a325266ccf1708823c2a66bc5810b71334e05183f3078a1b72666c585283530461df9043251523360de809e8a2b1ae4899402980ae00a40cf808686530124194433f9a620cfc31443f58d6a1b7219fc33f04be34c21a0c6b726e10cfe19f82691a610cfe19f8d8304e90cfe1a08515067e0e5c2ae839f0ac607ec2fa82d70f36183430588cd19a6142c45e83f51822333435b83970d6a0e9429c81af1b39334e45e8cd318ae1a446d04cd38d263682666d10d148e0d7c5294c11982231141ac8c1c919b07ec2fa82d70886361a3cdc5f50c410d066c18cd30682182c66b43418d720d0216bc6b90d6e102416b46018c1e09d228ac8bd1ae10d063288cd6867f360c122855d0ac609d4942833f0c06182c3078515068222f46d043419ada361c30083410f36470c68b479b8f363482300cd610c0234823d9c69117a9180627687b30d52343c8d78d90868322f46c68d7f087e336a19fc1fb1b0609d42fa92850d721adc30085e50aba158c2048515067e33341a08cd91b1610fc6be4341919a0d041a28d1a999b33346ac843f1aa9233634888cc917b0e5c1cf86b507e61b7a19fc55d0ac6102428a88bd12021a5c6b78d65067e348a942c6b7250950c6286869c9b0709ac69846018d721adc0fd84070c0217926bbcd831aee10fc669541b878a506aa17c06904c202729c0c5fd202d47ae2c391eb09bd43e62d183df21f21cd49c0541787aa15c4a0b542d8a5615b44c4542b86be4f623e3c5a707ca07b22f5c5ed0f8d07ce01a85eb03e550a6a148def1f4a112c7e35429a85237d421f8faca85310f42228de2a257019404d442d805610b276cc60922553b167628ed9049636daa13c58109ad50962d29280a84715642db54218b0e135a3e3c7c704594ef600993bca83f03441534d7587ca35d2a0ec16507b2349aa0dc6db0d95405e2c08537202d4cbe81987a6a3774cbc32386b92375462e8c581e0a3370be48cd541986f24bcaa0bc3b3131221d43d387af202a1ddc8ed86a707d950562d686e4a827183c218463f8c7e19f43675369875e4da2931c6e507f91db613d876d19f119d62c8851f0b6112ee9318675097550461db81d489eb1a4427a540f87be21d2a06c21b043a001c2e4919289e7167427952d38afa4b4a906c3d92419425e0a49096a73f0f7c83c4ccf8b02333a3c1c0350f054cae1db932a81b300e406c47b1a73e1ec2922c3db248949fe1ea927ea7ff0ec49ff487f839a21fa876c59521da16c2a05c33323c20cc2a04c3bd0d7d501e1dd81d6a80b0f341d554038022001c06e5401a6462dea9ffd04103ad435e0a390d6a1e717f42125077a0ee43ca9fec3d311214fee008800701a94fe62cb8725202204540f150e5a1ca142a145c28b0c6d4fde9e18df0a6e74dcc26f53f387921b3a9f6c59525954fae1cc838f06654f860978156a76307ec9d853dd8a8a1362713c4a31c4d199e17f866699930eec66453d7881a17842eb869b0a294f561d881d6a7873e9c21f8fbea76307fc152456f8ade15b45fa50d7894e435a9d2d0df083a1bb42fe8336a72b4c8c4d55207a40e0cca9c9c3e300ed0c7e1e3831ea70f213c173885690eb165443a538589b2136c3418420a7070ec4665537782c2349a9aac1fb26a94dce86f8336842b0854027536f8a6231e29aec0cf0045389e17e8e26a1af0bf486b467b831204da333c67b0ccd131e67284d9065e135a25fc4c7097d4d560fe826ea6a31c9c66845f98bf21072860c2fd06712a16542837106be2a0a53ac53314e9349e2cb90c103c129d628f852b14e90c8e1918d26940f281c1af8a08941714cc2988a0aa68f0e841c98338a6770bf40a38136a633344c4d34d5da0ba35741d552c980d60492949c2b31dc14a3e2ea85c90d0949ee0fd82010bc6174496452798f460ecc821525f8b2e078a542ca8506c22b121ebc3d724f5495e2cb83d3263136769c18d9ca4ab0d7c4a1524786c6269a71ec0111c7948e61db87270eb60e340ec92570621484e009800702b948362ce817303c947f604c8124a3eb0d5493c517d85a62c7a2a4c6730a911d7e3af82f91a161d928abc52702ce4e1c448514b99f241ac973513f8cde4a3a89dc57d19dd442e83586c0a11f1c946774d6385f2342a57dcafb1ac530f62f79090857f30f415f8c42987b19bc61e506786ee0c0a6b9c5fb04452bee57d8d7286cb0d9459d8b2f06a62d0a817c009221540b631082708cc704c43318302a0270edc2bc92389fff1a4c59d4f638fa2083272ed349252538a692386b09c4309ec92f4e1982e644ea703c17f00ca071a6cac35507be49e26bac5a91ae907760b281dc9aa718a47954d419a8202d605a93549a83350405a928326a135161db80b8987b19b461e4d41a72602d612280b499830ecc3604733a3fa1ccc3b38cc09a1709ec1da838c99831a4c3afc2f906ae484a2e3c3e10b8e4a521fec3cb07f91a8e8a58d408cc30f2c1d5465d876e4e52321c2a30c5a17ec3234549876e426c9ef44618032004c082434b86ae0d2a1a3c5870ad2118426f42bf8ce63302087c6610d0d03fe1df93d081a719942538302816b0d1c06980ff1a922cbc1db80b50502043c6a287250fa244fa087c3cb0c8a4e8c82540ff81a62d646a48b2f076e03fc9ea8b4281ff02d4972834681a70d1c05a8d490cba)))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c2ee85cf208616d42d9800101a2191c99b8409080e0074424908712221894217941a803b10248218d8d0b66008400b801d021604940de892f1b1a4cdc36d8936927306f404d492f830a4f5a3cac7950a39000600b800120760e5c1d4833f0545249e1ea837327fd245e2b990ec920b165466249018786417a474c0fd20ed234e885901a903702cc091464b8bba173c40d864a91630cfc15248a187c243b2442c1390166074a430d1192392418a424c33f07520e5c15248258bba173c2058407277611b4237881b8b161922400c81b0a4224023fdc48509321fea3bac77507d9189e2c384de834f04f40d345e183aa1c9c207c77311e1103620688e9096a24e41d8840f0816101c2f087730e4e07540e8856b0afa02cc48b84730c8a0ba444245e1a856234a257c4af1cd5103640083510bc2228448288b1076e103c313840d11a60be418a93490eb1189e4508021001e05541be82d910c11036203840d0cd219bc33989390c4e24ba400c5d70bba249c6968939078a178445089051162103c010800f0ca60b7c16c880110c250dc48b857d109220940aa836f1cfd21262f088a107be2414458840f20be2124469901b05f20d6491c87d4924f178449388a09a5b2414458857f0bc2228484a87c50fa234b22f0c5cf001e24146d0822110c2175c00b85e111a6464c34d86930c463ddc1238f5e9b43241446983e3081e175c010800f0bc21a6c3498da1226a39d26d0c3f3078a3e52482c3c1120a21841bb9131120a21843f9890510c24a7c1e0837707e60e6c1cc88a122d2249e1698884920b09142eb85cf0c4617742eb86511e491fce1bb80a28d3f4a5c359416987aa05a2207c40f104a1a7c09e88b08d3f103c09c8ec5253e101c20686810c4f162426f440f8fe6103c474869f120a189c204840728720d7c46946278bae173c04c88610c4e0dc4776469f9b4206f42eb85cf0812101c34f88b106f63c44482469f9b4206f448289270a721a7a788c627126b3bf4785843f1b7d249e18285cf0bc224d23f9cda10b9e178449381bd0fe60c14482869f0a7224d6497868b0ce63c4234fc8d30bae10242f08407126a1a7c34a8dc71e0a10fc7894f118812101c781cdc51e063c42493c7f3081e23a46d0840906d23ba40a1892f0a72241449389349e0710fc78154399b6e3b9c21f8ee882d30ebc0b486709c330be41ac8e18a0d31a4c1b082271ecd3d0e3489069162d372e7a1824f1b95103e20788011a8250e436e4f959272173c2f088b10d0e19bc1ac8f94a87350e420788011b4204e4469943b125e050c458837905be4eac450543b880e103429c93b70b12137c49a88b10cd2166c1ac8d04a873103c4008d41078a04e4203840d0d8e1b1426f892f028622c41bc83350732334a207d439122e175c2ee943b125e050c45892eb0ca6173c2eb8407120a18842078fb0a87717842e785d71b4214e431089350d321a447945439896a24e42f085cf0bae368420494391162050c4978539120a188449a86990d22249c7e65439a86e221497582d3114150de20584070c8a034484f4da19b4224128f8c3b323e136366c68f2a9d8b24bc09f88249b670f7c8764d0f9b663b1249bcd0f096a24dc3488f36a86b09ac11051e78b0a1ad4205840d23cd50ce2d2850aa84f1f449e051e78396479a821d4270b0a368489c88f991f2410aa13cda1283712d448553c39a2e3a729b8c5a50a194d9e1ec8732a41f0f94907511987c6446294fc4b512714a161e283c127891b0e14a86c2a3cf169c2b451c387ce4c727cdd3c3088a112c7cd51b1887a37622f5c0390bd5249e2148926a2673bec784843f1b7924b625a892ca0ef0f9c0f750438bba175c20486511e1d23e647c883b08f2403274dc5b30b6a15a26d0c4091b1a336225ac4b51b3b363420484071dfa10ec7854d91827e39aa6c6c5d70b9e18826c5c3c7041e479c81f4d839b064cc26c3d07719a135c60fb81f9071935be3e8939e9acb0f9c0f64d2da73e249a695c6bb0db9343e2eb85e10d3124462da85b320751e463948791097123f61e083f891e30f541f647f390023524458458d890a123c48844b59a1e24143f984b511fa3594478847d11f112d668789050fe615fc35d8407095635c477d8d2d1a5612d43d385b10b1e35bc2c6903a896b1c9c80a9331096a40a26b8cd0f0a562412687c7f31ae223f433687f31ae223f435d85cf0bc2101c81487cd0dfa4cc43428d0f1e3935c6203840d0b0235c426c8d7d8cd204e471b4d71880e1034a1347f3877e145c6be88f11ae24f443f94d838e5a1f3c9454d719b0e35c447e84e30d76175c2e785e10d0a1a6433686911e7535c66b88d870a7a160440d8d830faa171c81c883b246e224a6c1c407081a1c9c80a9331205204e433484de9ae3145c6c1857f1ae1361e28b8d830afe24046c38d709b07362c4808d871b05362e2cc88f89b0f14ec29b881b24fa23f26becd7d1adf35bc2c18d83920a35fe2c988f89afb15fc6b785831ae3241499785b09adf102c203846d1adb02cc8714d658816101c206858709ae11b433480b30d8535863168631059135662e485d30c95355603491b09a47014c015819904ae021a690c49f26ce4a0268dc3bd0ae21b0222ec0412045009622e80249a2f345c74d84eb1e25345e27484e71d4912be6878e67095e39ca687c4b30962) (ReplayFast.packedGroup 6 0x20340b2835710a61d94930485387c6222c1ab82f9076a1d6c407c13d062915ae361889f0ad6203c32c88c0901f007c00a83e5030a178c2ec869b079a214c407869302ca3a92429c2f91a161cce399880a8ad71de444f856b11011de604c87788ad71b0c1e6856b10d60b34429456b8b4615aa44fc6c3079a168c39881e307c6177c2ec81fd0cb64a4a44dc0ed25c1220643782cd10a915ae17c8d0b23ea213a148c6690d860f8c1e6838f0bb217440fe81fb22a63334148886b10de219c44085950ce647d443d884f0b121b2c1f7902c8523454c2f186c30bb21a6c3348ccd07c60f341c7889f05221b2c2b585890b2a226c45288ab0d2614ac43a489b876a19cc44d913511890a461f18669199a227c1f7829105a6222a148c59503f60a44169888885231a4c1da8359248a0a447a5489f85a6227a8a9c6c307c648e48a983e5242e48742d193330f69487633788a4a42f19bc41851e7876a44d28a9c2d3114544d613d92448d871454361505d86ee485a76fc5d920491b0e36181ff04020f142174ed3a672485a6e8d21d0cde479a6e5cdd11b9539f607e82c28d871c3c82e86c31c5709142ec85d103fa07ec31191048d870f042e885e303f64d7c715885310c6213c343866f0d8539e673e8e93061639e2715c3c11da6177c0fe800d03fe178c0fd801b242e4d549e2893701aa04747778ecf1dbe3cbc1618e2b06160acc4444ed38782003400f83f1226a454c459886b26ba438a361c6c31da5454e2e885e30d0e07ec8a9535f878207f4006801f03f64d7c435884f04de1de489a93bb10154d7e1e081fd001a007c0fd935f04de1de489a935d21c6209c9dd88b2a6bb177c2e881fb26b94eee2ef85d1027a1924737535f87820eb442988630afe4fa4431857f0bbe17440fd81d726bb1924918477983fa07ec3bc53558bbe24dc2f181fb1c223bbc7679231278a21ac1858f2ea69b07fc10083c3085d4cde32283cb27614ca61f283c520b9374612a82471ba144ce0a1880e9947328c89951e98b0647a276ecdbf1dba092c76652b381324d5294fd03327b549fe2ec801521a53a0634b834a92530f543b887d120f224a26d3c59b26664b2a6d2cda5088611247404da59b4e10ec6d24d1f876e347a936c6a71ded48e6435866f110d48c614a8ece86cf209c459836711d5487645986731261479e33688aa86970be41a550f58d0243d28e4c60f237d468e24989c4a2cb1a4c4d95137893212144a5510b890a123c53350f78592399416150eb9a92272a85fcd4912e142561f292f6a05705cc1ac869507b240aa103c20703c107ae008800703d53f162148fc4a0ef169c788504387ce03f40f441eb8b4e0ab407c81ea8da30f541b992950e56005a23bc4770de21f54368477d85020b0c82a877d054517861d885e0a0830f541d7857f1a3d40d63939015206940ee04c81c8a0330ec41b9829da0824d7a14bc297053a0eaa7cac0a700860002383c681271a4eda028c0510e0d3dde03890d49ecb15b42d84083a662020c2324f5f8b4a4752788c5830b793b162fe86ce9d3318bc05584588003000480c4d75800235d273fc00121d535760008d5c855b00041564d69800235a26abc0011aad1ec600087b09ccb00049a64da180024ca26cec001217d19e600086789b3700049594d8d800244da6bfc00121ed179600085e4804700040114d7780a606640404d6fa1a634de2e9845888f3393423c8fc09a631b746a04d2d899a150a653c03f2869328e6518dbb087a36e2651c44b088a3be2007c5710b2a003a64ac03b234512ee2bb84ba964b010420f4a059ade1f124c4d2290a190d062ae8563068250c249cc64f22861362109c35d042524de2f78648925f1844132921c8a2b1454698442d80aa10b2466c261119924b6415882f059a20b228ac5151a6d2446980926d1859242e1e983b10ae64fe40eb48f9893e14dc26b41d3827e074a478c3a107260cc245ec00101924d72458ce991b6e064c7324893912628241b48a0491270dbc1b98b248efb00042fd934c810b00b43be80849123002c8b24877994e146c651483b89263252245c45b09163252412cdbf049e3b722c6c3690b1920062768f088ff71ddc3b6c3b128551bd6348927e8d8315cc4c4464b8a660dcc2c6c5730b19189607e83e72175175e1f39230896b16a4474440d889210ec6dd4001800210346ce84b51216479c47c40018b5a00043728d8c8b1b26243d78777002f0ec447840018bae005c000840d0b1a50dc242892c8bbb1b7444145d780021fec20645cf8b2a33e2217c70f0755102e1f1908688130f0c97c440787764d7a1cbc3e11121094e37a802184a6091c7b2401d87be1db200bc01d002e00846ce8877104a02cc000840d0ae60eec25a81d712161c942c583c5072e0b4c449870f2076101c58c883a880f000420680fd0b5244c40928e3b036220021cbc0b3000210342b983bb03ae1c9c3d38001081a35fc2d840218816101c236864b08dd0076000858d0819005e0008397073e1ad4397400f8df21b02000d3370bba173c8218d8d0db616d42d980010c9234cc6cd903a800300048218d8d0b6616d436d870f207622f48218017001e24e42eb85cf0812101c3108d77283500061e190431b1a16cc2da86db0bba173c00080d10c8e008448881cb073a00741f94021875222c200ecd8d07de)) (q (ReplayFast.packedGroup 6 0xc487f820885a320cc92f88d0805738ac3f787e100561d941f48313079a0e3c0ff81fb05a24cdc15180b305ba1cfa1f4c7e10eca1fbc168933711be11fc46c402b8fc21fbc715802b07d20c4c1e68651266e201c1d886e507da1dc43e8885f100a20ac8ae88428ca338ac1f48887062607f42ef85d90ca20b1c0708895079a0e3c0ff81fb0762020466483ed01661dc415187d10ffd0c4e4288312912b20f4807890c910f177c2ec865103fa005400d810b110e22269498e2c910f1fbc44b82d1266e11fc44a487b816602021f4c7ef106a237c2ef85d903fa19441f482c701c2403a42fc5d90ba207f40fd86c381321b0a428c3511da5211e08e82a2900f0ba442747ffa03620b239fc081112900ae3f085df0bb200ac3b28846810315f49ff402b8fde1ffc769835103fa3b9401585d9002a007c2f1869b0702061479f84171d4e0d1441588b6805738ac3f086710322177c2ec81fd002a07ec7728ed70ffe02641398dc900aa00ac04087031e721cfc86d8f148fff17642e886231e551fbe2ec85d103fa07ec3f787ff048a188c40383ef04a51ffe35a87ff0fde1b6c1e283ef05224ec43228ed310be123c42c48078d6a1ffe9a682908fdf496c42847e181ae19c440387e110f61ffc2b983e121da14c43f7487b8db619c41e286b50bb207fc2f182010fd61a6c3498d9f07560f8c3f382af10a3177c2ec88478ca63ce2338c10d0ce2035a22fc2f305be2232176c3b708bd0b8e9c382ed05c621ca421c8470b8e061c4644805900a24b458b4827865a0e02189c35f10a9035e006801b104e035c18948318e564c5a405c53b231919c6338880a904f07fc0fd880b06260f2c151480b83fe07ec1e282a30521201e0e586b5265119c6086800d0036035406bd33701ad0d561d8857d03a90cce453832782aa22bc452876d064b4b0c3b84155801a007c49082e102aa14dc0ab83250ce214dc6e885d10bc61a147394325864e0b8449081550a6e20c42e885e30d0a007c0068157040207ec1928338864f0b8449081550a6e20c41a8882707aa201a0aac32706aa202c199815490230dcc1af881086670fac199838f110d20c62e8800d003e178c0fd81571b2d05561aa82e112421744006801f0bc60552405c35505c224842e8800d003e178c40581558d0e055480b8dd11d55202e1aa83271d610d56170882706e624841ea85a50762176400a829d1262127c86989070a1614d43478354900f0a74498432792420b84193835107d624b446083d5053a1a4c462432792420c9c1ea835107620fb442887730cd21c9c80a93310272405c92683b107da1dc43e8891b0b3e4b2a193c3d5064d1de63348778864f0d441d8892907d90c961e38325064e405c174880b24fa21ea170c9210bb2178c170869b0a7649fc7af42e192422224403835105c2304449842e18ba2178c3428921111220c4403837b06a20ec42bc83ed0ee61c9c0ea81391cfa0b84490888906a249e4403c3cd263a201a418c3510ba2178c3438f4b1ba20ec4418893110a20f341e9931d108520c61d8883111664f7c2a4872707124812418c3b110a24a841e683d3263a20c27a5c53b0b4a405c0d6927f2501222644489210a7617442f186870bb217440fe81fb205a188c3154edf86d20d7c452488991120e3c1e383eb110d3ac61e383328fbf0bcc3ef4eab8ce238da73ec20103f646a2443c1fd03fe0b4499e82c4866708040fd83331afa0cc2170c88705c2218a6d3c5a703d9222610081fb111124861ea8da7002e1dc43e889209b4f0d7c46a88c91a171a446d34921a52a232480e8920908f4a54423492d8d262042460c6df246522ae58c8770913f091c7ba48898662054493d488199ae160491d4879a4623842435c3cf07a2201c3b2888a90a715c48ed4851a6ea0fb2417c53326450a761d8829c9057201c1d883ed0ee21dcc3e88727203620149b088429043202c43781871059203e2958f64901b405497e480787a60f3c41947e98ae216c23bcc139202d1d960fe81ff07ce39f23afc5950dad1cce05d81d08d87188413946718ce244cc4104671827e04f4455456b90d621e41d7859f07aa414c338435587da4a5c358431386260bcc17487e486271fb4175887285a30b4443382e911190b4616982dd10e50a462f186c30bb21a6c168829107c60f941e681fd002a007c189837706f2061449685a306aa2144403869302ca3ac415992de86ab07f40fd869306aa20340b28eab048e3ac21aac1fd059a089c40581651d610c4e36185e30bb21a6c16883e303fa0c4c1aa82d320d2213a1aac1fd03f6214434983611ece091c7a5431385224174361838f040207ec76f833285a30a44361886f05a2215499c905c85a30f8c166888a85230a4436183e307ca0f34168882d106220cc417827b05f20ed4166882b062620141ab87690eb2203a189c37d1da50b4614886c307c60d54168876510cd0b461aa83130d860f343bc856b05a21ccc435456b8fd21f943ef86930ebd0d5618983550ad61de643782d10fd515ae361831306aa0f342b587e90fca0be4685937a8ad70b7c1aac6c307c6219c44483e3111617642e881fd0bc607ec34d86931daa0814428837d20590c4e2d182910d860f8c1e6856b10ce222444583b505f21d943bc8851040a0d5418987590fa248f4445476587c6222c44482f9079a) (ReplayFast.packedGroup 6 0x347ca41eb801a07aa2afc00d1179000600680008a2700346ba42d7801a0b5a156c00d055913d60068d6882bf00340af44ad801a368222fc00d1b3910de0068678885b00346cd4413801a1e7a207c00d1afd0fa600685e480470034011405f80be181a1e8d1950d95013602683ac84bf09546e94257849e3732006c25f001a095a148c6950005095e2ec85e304ae22da12fc25f05210036174800c84bf0a3c00642578d3607f6349800283eb1a640ccc6910005046e3d187c50fa24b32078c49f0a6e143a06cc3e701ad0226672804909b9021e6e4824f1dc9016e27090e480ab162c36740518d224a542938e28806309d401f8270805b04a402c86e88053016405280f08007000c79440258d8a1e12001c6290052371c01280031dc500a60168ef500523b542fa8269221e3cda016c0251dc6015402d8f05005a09440148ed500a200c43a3874d215a1c243c58cff010e3c7c0c8819f033239d4752812b086e1d0c7898f3b1db244b42f485990826463c2288575095a1e52028c05b1e0a00b40128ee3087e112c7898f1f086e47cc0288ea4806300c4789808923f63a92044c0311e260094771805b1e0a00b48f9805183ea38c2018c0251dc6094467382af1e62048479b402981b2009602d8f050c2218a4122826504be098c6e38ed51dea00b4012843f08963c4c78f843723e63a94718819924321c1486e91f707a100960148e7500b63c14314825f1daa17b41328dc704c63bd412281fd004a3c4c02b80311c2e014438290ad21ba33a439d845b1e620a3c0448f3680a3016c782802d00a2348c08d402580b63c1431482651b8e00b41318ef504be3b5412280250e0a42b486e84150e7647dc2558f31051e0fa479d402580b63c1431482651b8e00b41228051004900a602d8f050c5209946e3802d04c63bd412f8ed5048a067c12b87410e124864718802923e63c4a014c43f0051095e12b803687d345dc79f400384d6000a118c04b0e29000e0018ed482373a947ca8e3081b3000c771405b9e5217cc06c403584d618a2012d1f31c61000e7988f2900061c2c7894003804a000c2218dc680070094001843b1e09000e0128f290c12018c123804111e617cc211845b0956046c08684411e3e45b48d78f3b1cea00d43c187390e7a1d14388805b046238c408e80651c2e0a5406280030abe064404f826d2211046e79485f3004a010421184ab048e110478f910322c645b48d78ea51dea3cec73a8035025206542af40d9a2023cda012c0d9004a371a06ccf290c12018c123811b1e6e10b430587030e8a08bc32a8f30804b091c3778e31004a385c01d8e39023a1ce43bd80d91e0a465c7984025804a3cda1e8d0251e750096794860b048e00948aa8f04875b0cac8cc43a9805a112c28943678016001c0c5433f807e479200fc3b1003d0cce2cd84f4852f0cfc14b43278a7243d2191c5890e0d074e2bc81d2863711148d8431386ae466a185c5371ebd0c1e2c088f885c709846aa42e18b1618fa0f9c30f03e507ee1cd81fa85b7118c74c42d58bea329a168c63d1a490ac69898d6682bf1ad40af42a1876a3882100c33f063500c60188d0683ff0cfc19141fb8752355a0aad2bd0f4900ae25184d8803f1dd42d8401b879619149324015940a4112006c2e303fe080400a800d0e1e006c01580d68037006c45182d105be200a00dc1ff03f60f0c6b682a2801b005417181ff03f6006c9d882a7200a0eb41e580b30666003419388ea801b0ccc0598155003e0b6c1e882d50542034400683510562218c9598366856302cc0fe81fb08ca1c9439687cf20520c1c185876905623b0a150c8030afe0da49ff401f864e228a00dc01505c6006c150802b003d0a8638781ff0402035c00fc01f05ba117c3f340d78d6a198200fc313078e0ccc16e88a31c12222a00dc2e3003602cc06b82a10e1e07fc10086b5003d035e87188ea80370b8c0ff81fb05460b8c1e588eb002a0f1c453928b0f9a1bf42bf8cef102622342ec85d103fa07ec22f82d90fda1b0c42b401585c6005400d80d705c10c9e2bf93e908c90b863f6867111d64a2c3e686fd0232119200dc01b05c50b461e1831281af1d9441a80d727e223aa06bc1ff04020b4200dc1fd267a102a00ac2e3002a006c1f580d700360fac0ff81fb07d215fc94587cd0dfa119405982a3078e0ccc67787de85a31ad41e5870f003f00ac1d5401b876220442b5876503fe08040fd801b0d6a0f2c99b82a3107a02cc2be870f280a4ffa00dc3b10eca212c819840e802b0b8c2ef82ef05a20b841af886b10be07fc0fd886307964cdc151887b10b100360068015003e006c9ff80810ae62452170c86b03fe07ec46a885507964cdc959837b054622fc76f887a85a307fc2ef876503fa1aec819831305c21cc41c783c705860c9c0708e0910d60b422efc2ef07d6035c1d883e90bbe0d4494f82f30fd5177e2ec85d103fa07ec179902d0fc50fa6179880285c70a4443983e9109e0b8c16a87e510ce0a44439884f0eca0ec441683710ad722ac66543e987d21944437856b05220e0439f85df0bb2178c34d86930cb63cda39fc29110e617640ff85e30402208434d869303960f9c69d8f3f07560f240aa86e08ad70a44439837b0ad519462ec85e30d364e2c43743e9852221cc1af886e8627177c2e881ff03f60a8c3ab93b08413))) (q (q (ReplayFast.packedGroup 6 0x1d5e1f1872e8e87165c2b98b190a6625e239fc52f0cda489492645eb8cde19b42f5473da5ea08ec0398e3a8d5f1504790469b8d36167c4ed469b8d36257c35789e50e7a42544df83b10d4a26c239ec9e713b640cc3ea901d13611ce609887388e77493c853880e8e7301cc0c5473780b203a438dc727202a1c6a1f6c7710f4a1f141f687e90d56214a34dc69b131e19644ed471b87fe0efc2bf933103ae4b9c094802f2389022610d922701111a963da872b28551a6e35289a10e3626fc34d835313611a9638d89bf0d4a0ba44c046a58e3626fc35282ef12dd1c6e9f889e724b61b6c35789e48a9b4ee42a683a28e231b6c941470b8d3a07f2357c5730d5e14c44e446afa64626c2352c3c70502083c81f89b11a1202cc87189e70c8a274c1a18f57137d0d0e2be83e101020d0c9ea469b87a60bbc174896f13020a0434d89a1041e40fc05983c71a12020460889d30c8a279a34dc5a3075e41622a6c3ff0cde016411290451c6e1f3409481410dfa05d423291e30e3510162c3855f083647b2201c7fb0f5d0ffe202840307fe4c9c3ea901b0d3615341ff8573080a100c2ca8e350d5e337435246af87fe16542b9840508064c9c3d38e350cea14c447f46a58a6220e234dc69b07fe15cc20284030b2a38d429888188d370ffc2ca8573080a100c2998e348a9b0ffc2ca8573080a100c71a854d0d3614cc40a454d8a9a1a6c1ff840508064c9c3ea901b106d1a6e1ff85950ae6101420193271c6a1dcc3ea83b107aa4fb435483ec8a9b0ffc34d854d090e12043f8454d8d360ffc2b9854d0e5a23849ea81190ff11a6e35283ff090222ec1ff857309021cdc3a1869b111e12d4472469b87fe15cc3a183db080a100c2ca8e350a2e153439693270ee60ec41f6900306a204e434d81c28d4b0ffc2b9840508064c9c2a6872d0ee6238446183b107aa0fb49ea835b01664c4442e4679865640122a6c3ff0ae6101420185950a990ffe1ff89250906240a2cec3b102e6167410346718c5e42ba330c6a50d7d12e61f285a90972483a0f8c5a9095a07c231ec3af285513c605381c1225e00ec01144b9801a07b225bc0f901ea008a200c69108010d36113834c88030dbc35743ff88021a441ff877488030ffc47f848312450ffe1ff84010ce214dc278863d08b619e43e386610a02140c44184b7118e21f434980c31f46482470d44b78ce218f42be853b0a2e0ffc20284b70e7204fc25c878f080a100c3cc859f0e1624aa33cc6710a76145c3888679096e04fc39c46798c7a15f4338853b0a6e19e2388c63d0afa19c429d85370e2219e641188450b460f8433c8165118d1c4631e857d0ce2145c1ff840509721e3c25b87110e16213239cc70b105112de25b85a50b0a16f2388c63d0afa1014388463d8ce214ec29b85170b4a0ffc20284030cc23c44489881d0af204fc25c878f0c7a243a388c4030ef519863388537096e198447d44b78ce214dc27886db0e22145c20284030e1612dc3c787990b3e24aa25bc57909e219c429d851707fe101425c84b7027e19a4666882889e313c446b848311c119c633885a509e21ce495c88da8e7313c4338847f11c119c639f85bf0b4a4ae436d89190e7219c4477852d0a6a244c39d87790b460f8433c87d502c22c5c34780f08ce30ffc20086708e7720fc66e881c8b77161436d85ba8e7313c439c86db0afa236a39cc57f0afa246231ec59f0f3113c627887390c7a1cf48ae891c8c7b1cf431e858509e214b439d9303103d1cf624184f08c7b13c439e863d0f3d1cf61f586df09e21ce491986608e730f54241873912451986241891c8c7b14b433044f18c7a23bc27888390b4e4ae428b876b0e7a1d5c3c244f18fc2145c27888190a761cf447f47e18c7a23bc95c85a511fe0a4445d4779a02a1c9c9988779205103c62d280f08fbf117c011841b09b11e8e340904a8f3f2424241892a8f0b1e1447d4795886243542e4800708411e4621083068e73148c39c478b8a1a186419d4737880a100c39b47858e7620623bdc5a30f311dd634e80028ed7145c29d869d00061cf434988ca8c7b15f431e46719df63c5c8d68f088c7b19c42d1863d27dd1d96020806b013513c628b873b09e223ec3abc53711fd13c62ce84f10d9a4ff23a1c4050806166c3b5898a8d3705f447f46718afa1a6c1ea8841080a100c338470782721c1a34dc45b0d3615f491b82dd080a100c44c83d50ce3167c338473f891a11fc47b473d87aa1ce239dc3ff080a15e409f879126c10a4634e82908e7310142008691252a166c9c446ef8de21bba39bd39f0b3e1daa388c57f0af224ca385c57f07fe1014926866d22251c1e34090168e070dcc00b4679880a100c33c46ef8faa4a52361d0110e6a1dc43ed8ccb0d524b2a34dc69b08fe12243fb469b921e12443fc46798e6e0782338c76b20f119861ff84050cda15dc88987a289e31014200816709e1196e33494088cab13d40f846518a66295a302d3b70d021812128cf8f1bfe09447bc463f9f6a10fc7e7463d88061014378460786be0d8c1ac8a36882b1614367406380c610f48c1917f082917a62b89253258117961ea83b3282e15c41f686a90d56492c9f645e3849e09547a245dfa1d630aa2ecc485168d174607e82c6867f0cfc09e814314bd0cfe51c813f184d097612e833e8aeb17dc31783e8801b) (ReplayFast.packedGroup 6 0x438c0598d87002e0b745108a1f1b0242645184a21a46e28b23f8ca570c7a0b745209237144519863f88660929f296c179894e93d703fc4a247f18fe227d450083d51b0e438c60889ed05ba0bbc059914113de42644f547f18fe228845288a35965249c2510ca3514b60d0c16e80b3018628cc5108281207e0bbc5094a35970a295c95b906b24e11fc61f087f1149629145288a35061a4ada3f8c5a30fe2296c52183b106a641623f8cb85146e295c3f892d4970b15ec1d990c9198119865358a55149219844fc4ac982d6059c5644af9827a04fc61745218a4216541ed869715f2152c43a4b478916123c0cc8485195d23b61ec869511d92be64c5816b15f125de14380228a3b05ac34b851c88af115c4bb4a9585d22a5213fc2a504fe1b3a357c5ad0d5d2d162e98d5a95f31a5c9634acd81fa0f941e1828120c6170488c895f20fe41f4732825b1a1121464c5885092bf03f49cc904283331a740cc4851a0722a9a3a1c691281d19861d990c9251517961d983d50b2a505c2f283ed0ee61f4480a866127d90c96192942a8917442c24c848f09161d0c25a88510ae64e523a1c48f0e86257a2a6d0450f8a40442a64abba17610b41e5907f0ef92a7e3b68a16941b21745068458950b12144fd462d8b5a4b922b1d06307860a0446c8563213a229c1c1864704b618b420547d386ee1f4a51dc485153d283614482c4940b03dc07d802291270e145428ef686d7224c1b5914e93cf407454149e5890a2eba4f1d3231599155e74b85570c821c3c6a18d4b085a03ec87b49db890a2dca1a6d0450d2628ec1e0900907e628341a8834c84e7025413949d387be358a4e4d0a9080d26fe32b86dd1e71122e24589bf090a2fca4dfc57307be24a488549b181ea144a4d0c4851195263e298853313ed069e1b781a693031214516496f8a6614c42958a5e92bf124c56e48c38096230a108c007042116761ec859c8c0b0f24302445785e6115a4a0c3c725890a462718290919b01a4466493187b624c246cd06305020f8c38783c311b111de2cf8476840f0f4c1034933909234a2498c16b1d0124b61e98d2692570334093401f8ae6007a48ac35d122924a629990ec924b0f2421b86ca924712142478c7e924312145e2491d890a2f7248dc65914cd246609480288e330a0c1428458800b1c64002491587624f62489c03d023d243e216903e88af0b7c1758b5e8517115c145490d8d02137a0ffc1ff2755242e307850a83e34bd40f8490982b239da483c0410849240e1ef8533122d07c69a281f091ff437c5a282a491f7093c7bc425584aa3d8247cc5870832136247bcd8d054523be2fb8338909f0df413a42118016084442748eb8d8e18ec91048e580da4312470c67315f1237e0738a8a91b7117c0e448d983fe0a8a46bc54f22f523561f28cdd07060fca468c5cd2101232e9918bd083e347e40f848c9841e231e478903e918b127c46088bf0135230e7a691e10d9d2306020803d09b122fe033806b250118de2c488050d9e18dc2074601841e207203bc0770c011e6e4c4884a8c03180413a879b04dd044671781111b8922f649c84da915f038c45748bb808243ca45bc28107864a4484e418d831a368c6db81a31b7922ce2a7855b08e50a362e4828c81a7159406948af81ca3002455c1cd21b1229e75682a6914b083c6b5903e8fff01dc12185108bf70f8c1e185c1223217ec83f907d223a44922fdc3e305024e442e080130ffd158e15485fb0545034e2b180d30755228e80893b891334234849488b8932222a193c589064d11ae2a8846a90871a0c4214897893e142c03a9170912b14c4555488f8c1e1442446d3df0e4e1e9c40746718e4e1dcc8d0415f8ce2057a445c9b7090226ea443c49923451e2e0be85a90f16456206cc28101b121f61c086071ded21ee22f84da90e7010402581c090df0e04303914890d70f4c9b44867a4aa2512431c373248d217e1c086071dd521763198857815a1162303c85d0c0e215a42ec60706e60da451a48598cda30ba42bca4506de303a42ac363166521462998948909f0c0c2ea9192909b47c41a98940909715448b748458a8e3c8232ac3e70ca918fe31f8dfe90871064a104841a2e646e4843483f8032129c91042cb86f6083c04882ca905305fc414483d8a56320a41cc6410d1520de299852b14d920d62428aba83df16a41f381ef03da060427a48338a562b5a1ebc36107ad20b60bf928c905712144ae482982f2008a411c67325821a4c1ac9248904301c4011481fa45245c212fc25f1e8d20764789287066d2066107903f054e1b146b5481585b615a2409c5a31b29056e009800702b5204630582c6900f14b433986b28e731ce416146af94ea1aba0bac1750e3a0012187c30f0d652016320863b07d108ae115876c90071a4c62547ffa0fe0c0a385c69b05e61c2a2a4c2f906b215223fdc69316711c4e9fa89e30e26184420547f9876e075a3fbc0410391176e2ed93a28fe341ac95b47ef8a7a335a385c70b18951fb62f48bd48fd714c45f647e98d262e123f3c6930f651f963498c5c87ff04dc011402d87fe00b2014c3ff0051020e1ff8082800b0ffc00246e987fe1ba2375c3ff0dd51f8e3498c608fc314d4358479f8d361e6634e8003092e49d23c7c6df0b791e162bf8cee8ef71c2c636476b8e1631ba08cc1191215)) (q (ReplayFast.packedGroup 6 0x299e17482dd16d108161028a9094b70b4c5fc4a5587924d92524ccdf25ba11ca51bc5230d6105d6237847108361154011413b827605d2510c0eb01d22ffa44ec2d31139286e1698bc8924f1cac9e08bb281870fac22d835b143615f4061892694370fac372845b06b60dcc1ea857d053a347c5dc841716f11e2e2be8d1e8d9b13cc366920c871b1e2c98f427f8eb60e3413c827e94331a44924903893f30e8417f90f693d71a7499a800291df06fc28181c8886f19645d9435b886e3204012835b15da23bc4f882dd17f123be1748baa86b710dc640802518be36d465a82e917560ec416e8bf90ad60d4c1ad8c3114362d3a2bdc0bf03a110de01284370af6324c1df92e70f8a1f444778adb253a452c5f191c3191e262c62648ef886e15ec51a8c928af710dc01289eb13f228644f88aff0af6330447787c493e30a044f84a19943215ec66087c50fa24f041748bb294330ba45e049f9886e27e42bd8cc10f8a1f449e082dd17fd27e616e8c0c93d710dc01289eb13f228645108b8505de2cea510c2ef16b1286650c82cb86f60b2a50cca1907aa08a46084a1998e20a6c6da8c431436330a4f5c43713d527e637193a885970b2c0a3894093d70ec42be82dd11a630323bdcb4305b22f8a21bc9f9004a10dc510891b1b1227ac43082ef152110de01283490ef610dc4f58acf0eda1dc4477c7d127822bca3bdca371432470c3bd829111dd28de174886106be2e1a515c42d023d0d2637291d6856b0ad41a44a2387624162510c2e905de2c3250dd0d7059510de1d882810b4610dc3528c62886f0ec49e087d520b21c9c21b822894330ba4552466b876e19aa504c3b7202619cc84d49f988fe321a4f8d04307ce03f40bb817b12be10b49154437a36e10da4f6c08d004527ae82183e701fa05dc0bd8aba84ff0f2c13f42cb85020b2a4a7c2ef023e02645864949828e0534011490f8b120edc1e5941103ae04e405984db0d8a4152165c2cb121d24ee49d82d3127b11fc5ff493b88fe2eca463c20f06f6231a48dc2ef05ba2c7a48ccb8711e30b4c5eb48ef85d22e1a382c53923a91bae1cd839906f645a22cec6eb0e0a35da155c3370d8a0aaa0fcc35f0b3907de0fb81f90ed11e4e2cd86910f264b42452c5850db616f2442c2dd05a628621c5c69306b2158c17c926a856f0e2c15b485f885a0a9a426c3bf20692026509835b14a11bbe107903f114a35f4478466191de10c2300c49d0ddd0a6e14d91a0869b447c9654025804a0d345344563876e4912060c819110a1802012c0c1004a0e74248c6db23ad0e7636d925a804b00941ce849114320b4c5134491873a0ba416e8a14873b0e7452a847f14ad0ea617489ec873b21341d4839c886f15f49ea43a985d22a7c1d887710ee640443e887270afa33441aa81d7005e158a1cec2e905e624f2115c693045500960128a5514ce167c1d8905906be2922012c0c1004a10da1a1c00320923c9a19dc3cb0d9e4edc9d1431f863e4e8a0c2c3cb0c8217c43674025804a123440440258922161491b80250b66217c0c242d5a1a60cec964418585020f2c35a905505461c3c09181270c7603dc07d803f11d6008c251883f0a85009691b83cb050223fc2c286b51232174c01286290c22182c30782c7058a03ec1ce818505aa02cc08e8ca3068506160c481850b4a20fa012c919075248dc1e5828111fe161401280b30686198449a915b11dd198608e866119b100961e5828120aa0a8c012891b127524661d4923707960a042c289190c820094310893b12360a8c05983430b7233dc66c85a5216d24ee1c2862a9237083c1c0862a923348dc1e5905510bf02cc42f487d80063c5c3548eec90bf12341a143a987960a0447f887c85ab091414083cb20aa0a8c81f86c505aa09a4303885f00c23bcc77383a91b6d21f62c2887d0d8a3d4c26b48ef9eee19821a1ca5313ee0d0c523487da76e0e043038eee892312342488946886f03042c284371e72182c7954861876215aa21bc3cb215e18ec365843710f9202652982dd1451198630a9173058d036e52283611411030606d80c10db90d3623f8a7081b74ea40608661110627fc9f88a7c81831984430834d0182286c06d82eb1291036e94587c501b60b4c51540dba46e2c644fc40c18cc221841a6864d01b649c46c390e301821f143e690110fa21bf49988563142a4e7c50e456390120434157923713da4ee41d192b71231036e06d8e11017a030c49e434d90c20d348198a670faa4074524434d90c20d342b188ef01fe49c43e287d1262e250a477c0ff127d158e43090e30166158a1a6c86111de24ec515891b13f20f943e38a6702c24e7c3ea87d7202a1d9c1a68a48927748dc9f889f891df218447792710f8a1f4449d939f262e292a49dc47f145923be38783c307c60a0491b906306a24fc41df927121c61f2c059875d213a236415189f104060a5c337907a90c324ec53545c190c21702453c8a7074223ba49dc47f14e5020e0948082909b0ba450d47f182c203c2330c6610fe229a452a884d05e62522426d23705ba28aa3f8c7f1129e27ac2bd83d505e6330417489430f9e24f416e82ef21c630443bb893f127602cc84c884c8fe319843f88a5b14fa48dc16e8a328fe319843f88a45149e0b7491b8a248fe349c43e287d1203a295c93887cf0eee1f143e8901d0fe2) (ReplayFast.packedGroup 6 0x1ac213ac22704e9102e28e8797131508de0668d34846b08443728417009a06446c78235046e16ac6408c8d0afa04fc20545ab90622452205c5e1191a1a4c98b852f1c5108de5f18c051a9a0a7211acc4d1a9a16aa040c21101860f2c35a8081046a0a049d583e30aad08d61088081046e1fcc11a804c846f030c0408211009a064409082358526061c2058ab282430f2c107837710322074066812105fa08d2090c37722d20e6c8044081809a06446c780c304220484372804d0322105c8f78281010240fa11ac23702ad02060598081046904860268191024236041c291488b570a746344121842201340c88d8f0dca105c11a804d018608440909175016606446c7808082431b9479581211e7102060c38080846f4edc340881919da10b417f808f100a08dc9584081989a3544040431392361dea11acadb15ee0f5414e42118186084411a82810396175c06c904320fe4f2211ac04d062608d460c4313809a0c4c1ed936715da2bcc2be85e320f10c4e62f8acf0afa2c648474211842219aa11ac1871581084606185ab009a0f2c11a831304220f942d4920f11aa07b498980f5030212b4352c42d0ce302540934211842224ec559421184224d249b3872522762bb2108cc5f04222b3a189c04d0ce22f5c1898c088ce30f7c0288cb508fe32ea31ac3670d1107c66048bff0d22149c0f845e3a6da33ba2d5c04d032221ba27dc56911d618d21adc7190ad1084697787d50e4e44ea040c08118bd0136061835b04220344322904b00360a9c1cd804d09f60eb61958cd2809b030c00d82830736191406882a7209617fc1e590551e9241841fd83ad009a0ca408f8007213e43c4314810b0ab6337489193350d3a3ddc85c8fe11bfa3e6c43b44fb8186084400d827914e229041db859f248a293a108c0c306b600941089235250619c2108c0c306b6009410892eb200e1bac338429397ae0b6459d421181860f2c1ad80250422033427d829305020f8c97c82a504420e2e2e4907d1ab50a4e27d80c3019a031c05983cb05260e2c98a82ad1c7607b408e92f50a9e1b3c8cc85e287170e2c36c83db0d261b4c3ea87270b4609d41b08d050cd21b3c2c485ab1792404c60245ab8b463654335438b98be11fc631429381860df44809061079a16ac1498aed08fe2bca149c65707160a4c778438b8b461a4c36987d70ece0e2c335cc3108fe30e22d5cacf0cd6406a27dc0c3018e02cc1e586b50532190414f86c70d8a1c3c35289f107c64be489880d70bf60d4417b80fb023a10b409a88ab026223ac0e085ab09f64e3400186931832282463446a58d4a19c22f1ccdd0d3a4cd432b82750bc6380a36ccaf315222b04559859f1b2919c613a82d90ce11a961be809904de4ad413b433b8b120cea335c7d50e4e306462f83b70afa075a108c0c307960d6c012870f042200943358671927a2fe2335d31105b209d2205c2d915210d6e061926306b5084614083e325f222dc15180d700160844181907f081518ce33586f3100d174698f90d7096d163e06781268af70f5480c451d8b36147225cc1bf013248ba21bc63322490ed633893de869711bc66f887882eb157c0ba40b987c602e2149cbc906b22f5a13ed0712166174213acb4f08fe2d4211ac357124d082613d83b483e338a4832416d8b464912061c0c302da08d45ca829302da0d2c11a816d01862e545d98a1f07ca04345b48657170e27ac90780f50a2608245bc9009161a07c41138ee08413167c1db813d1ce212e4024804b1c263b4478085ed248a365423f827d041108d613a823502da0f9480489eb096a29a21b2cbff044e2d4213ac16d06961c0211ac16d046a09d4149ccdd13d509d60b682350322030c1ad8c21069203f425a88e92086323c2c7816102f605dc62686970abe0be41ed86d924561f5c1b2908a846b05b41a5823504ea05b432b89eb241e03d428980cf1436384c14982d317fe2f5c1dac59f0ac509d60b68275069712d44f54275804a05b411a83e5123227ac34983db0b521b4c0f687d702c21d9c1a58a1a846b0e040618a5918420dbc8a4416d82da030c5ca894f04ea4bac11a427582da2de40618b95154a09d41f18d45170d09d60b68235886e2a920b6c16d076a253c0618adb25d60b4c559416d876a253c061816d25d608d41728b42846b0dec04c819125d60d6c2c580c30dca295431c8c4d124a1a4c11a8cf104ea0384408416d876a253c380837902da168c352858b077615ec6af866911e2168c9d9917c8af70bdc17f801d17ae4a2458f416d929e0ed43808379021a091404c83bb13d6195c44e88f11de21a4c8af8dc3276a000c678817102da1c944778a210b3a04e42bd43b5929e030c1da8adb078a0b4c55992f905ca2a421dac94f14b629ac1e283e325f20ed41728b2e876b0ed417280b9167529ae0c880c306b630846268229190e16841da858b0dca158c95b80b90faa0e3c3ad86cb0cd233f252dca5b14d30b948be4a5b929e1c041be8a1b0cae23c41ac8ef0886f10dc5b4494f929e2bcc2418ae4929f253c52d8a7094cf0d849b14a5b8906298a4a7c18718c6120c62c493b97ae4d9c5e4492786de3062380c0c305a62f8a1c3c3870e011a9649d8a5a8187030c1748bab14ce2e1c352894f143e249c48a494f81fa410c0bd81770abe253a352c2e9170e0ec455285a30d49))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14cc40148118cb220da32dc49f236a327c32d8b9a900f024c4f6400d801a071a37cc00f0df120162958531192d200e32c8a728fe7196463a47eb81da038c4ef47df8a622e6a3ddc3dd21d91dfe032809e8ef714ac5504743824649a4093473b8faa4e7a38dc3bd11a51946294865105ba121464240e98ae60f742cb8d27268216c402c80e90f4e405438d46518a521cec443865105ba1d0c242853118e91d0e29483dd0b2e043424285731a4e4d042d8805901d21e9c80a8c8911ba1c6e836871a8ca3194416e85288ca314a42f184850ca20c9c41e473b801e14a416e86bc8e5f14ac6d946f9890a124c56f46bd890a2b52332c499105514a60aa892089ab14642948bec82e30f642cb85710b62349c9a087a702e21c9c38d80a508c9055639784d506f20f040aa8571001e19942cb86f902a2401c1cc83cd066a167433485390386058435e81e08df3165c1bc83c1200e0e641df8b070e761f549538bd28d1316b4a0c46658ae22a9c44a93228107016404181d489ab003c3978155110e13542b886650a6217945ed4665821a165c2b885b10f4e1c9c33286bb0b5a1b9c2b883bf03ae07540598139118e354a332c5970ae216c43d390151a361c9c35d86f910ca0ecc92b892d03ae01642b7c0a50e3513562b885e515510556397800f02aa0de426a85970ade2f642ce92c10d261f6c8b0876f02c2203c9378c068adf19942b7859c8ccb15cc80383cd21d9135655a84d50cca2ac42b986750f4a1f444284665864e2abc2b6866489ab2ad428f852b15620c9c557413b8776501c05b81d5005e04ea0aac4d502aa147c3f54155801e13543a1859702aa0f4c2b985b10f5e1ddc344876d17a905565f0815512e91d0e5548ab10a3e1dec4ba44d5801e1d0c26a877f0a622fc23bfcbe507a6165c00f835f17b1135639784d50adf0c9c3bf44d58e5e1354193856f114113562d6831f123a165c4b587af0eee13523bfc5310a562faa26ac76d09a91d0e55a8743091e2ab23bdc7af0eee1db45534743955216b418f8a948df32f942b886f91a362d7a26ac4d517951cbe4c085330ae62682332d323154d192e1748a1489ab0ba45ae43fb8dce0a12007c4d507f6003c490936b12390eb62428bd116364b041b08e28801f0fec26a866512422d1c00783c107ca16b439783e5201216b41d6864b14060b9450a464b87ca16b41d6864b0ae61dec3a1464b8b3a1ad40e5864a8ef714cc2b985950b621e9c393840726462f4a007ca270a661dec5f283bf001d1dee51385330ae616b418f900b0b2a2d7c5ef89c90b6119961fd8665093224fa332c4990ae619923a1c82f16b9199641789848baf48046b5458f8baa4f3a1fdc6650ef6163c1fd85d71202121416c8b2a8baf1d0c16985d68ef72d1c1fdc6650b1e221c3bd83c307ca0fcc44185ad01a21b7489e904b283e0fec093477b890a1d0e1698b728ccb163c26a8c1f09023072181c66506051b662438c1e8cab4c6c5d7458f89aa195436c936b0b1d1c0616c8b388de7147c9b7458f8b5a1b9432b858f0d3a17463758ffc8b1f1744049858f12451bae34888028d8315cc24e85190d811b6632a84d526d6222a363c5730b551b0623b84ee8d1315cc0b1466b86c64afa1d6d04b0c8a0eb4a0f4655890a13544818a5707ca402416c8a0e8c9716a41ff920f02a6052c25b461787be24a22f1c3df122d135616e84d51241175e23e8b708b57147c3a144d5910e0b742b984d507aa16740be83650ba2145c049814d119606fc2c98351003d167634e87e7000513561f585ad0dca167420b851d0a5613522cec5730c961794519451d890a2fea26ac6c10f4a1ebc3e88777278228b448a8bd087ff162c34093b7093e0d3c85843658ba205342e8817d01260702029c0530b390c7e2c5864514a90ace01d914682c719d40b187a4852713b478a42858b5a1eac2a28f2080871a24021891284eb293c34b8a78849714e446d423b8b0e1f7a11ac093036e0ffa075c0eb00b21c6a0f8c1f11eb908460d28df0840b0e4409b42018016001c0c741f19eea092c6fd41a5888e11346ec412180da39543bf40c39cd6397c0cd8da28103012c2104073840a2a92026c0c3079601cc322904b0102507c00d839b009a0cac1f9404d818601cc040801b05060a141cd83cb01a2191482a858b0cae507c825804d032206947a483fb023e03e40f88121081e08047a788d521e24f72100d22304d2096c28990d50f7507c60ac804909aa000484f855b03d90696061807300360a0c8258645283e17fc1e580d120aa195c0d283fb023e042c003822104d23c920d2c0c300e602040d1c01b07360f2c1f941218322151c53b8f1a81b303640d181a51b550366745819f1be50206061926300e7030c1e586b5042202040e581210502175c07e83e701b2352c3be82c31d2e03342168617046601cc4028655063e153c9f941218102072c108804d0322030c1e5823507ca220c1f981210cae0d44149823b0e7a09d434093b704020ce41d082fd0546033419184b70d3a1a4c0f88f7b0566396a13ac73d0cae09d214cc9b1241d08ee06183cb046a02041f283f306a208440268191110604840e586b5063a0a0c11d93b70296054c14c84b70a26047c3c38e3a8477195c0c893bd047609d613a86291ee509d6149836507b6167c36b87d70df609d460286930a5e) (ReplayFast.packedGroup 6 0xea60e481bf0a2e4dda09dc08502760ea42b9877b07e90ea609d848b02760ea42cb85730b621e9c393900327aa00bc3d29011200204a408c82af080621b401443a9827615cc1d4940082770ba4042813b00ae0ffc09d80850ae6015c99192eb158904ee174813b00ae4bac27ec485190504ee295857300ae06441f0932302c6165c2b985b10f4e1c9c1dd93411a4e01646b8813a89730f4c1df85970b62495c69387a700b21c9c6b8856f03ad0e8e04193b8805312149dc80290745122e295880287ff4bac41943f5a6462a621d4d2eb00ad0c8e3348d84863f12f41a742e389c2186c8c9408580ae0214171831da08605ec0bb80fd07ce024c04c861485c70214142c0fd0249021604283e700ae4c74080c1990e15036e582876d160502161f3900700af2d1c04282850b5a1b9c02b83050972221c080828101a240fc1c285731dee036c2f28808810b0a1402b83050972221c140801b09160212142c057110e0c1425c862d27560f8c1e382810d6a155a080c887020216b418284b900ae2d1c14286dd25060a04068903f070a3bdc1b985330ae6165ca0e85b1265e313a080c5ad060a12e402b8b47050a1b7444383050972040402b92830502034481f8892850b0a0418f904b0c8a19e49d54259875227d210ac485188d077e2428aee80af015c5a341538d5e1a740fe8a4c80af054c1428887060a12e414a810100ae145c4b7898f0b0e105c2d7849f0b2e15cc421825905c6023c10a8e270296058426c831d01c2077c39890150a62121432d431d824611a479942e38c52282c04f80690fa50966443805702a625bc20b8101131e165c18284b9052a37246a9812519ee113407082151c4e052c0b08e7703be0684808907514c9015e18284b902a60a1469e8d3f110e0a542d68f21108a161c20b80571aa633dc10a8e27029645e42298259192a3cac136826b274e0cdc32484cb08dd096609184631e65015e0a982850b5a0404443830509724b8c422849f09563c8469e8d3f021a116c6e4812501c203ec093855f1c4e13f4280825908ce3c541228f070886015a12cc38511263bdc12c857324ae4d041ec8b3282a716b43728547060a12e444381010b5a0b8c3d5815285c70c1425c888727563d5c1f185470b5a0fd424f83ff0a2e282c31488430fa61b749db83230b8a0c7417182b902490a5614380f708aa03240584239824a049c07d855e82a7062471383f50a821b7434e83c107c63d5c9d593b705c2199c001863907d21c3c14a8153063a0a1c01187870472182c3e985458d5e1fea14ac69d00061a040c48e270c0a151426e86af1c1e33943f482951d9518169db86050abe03ec4fc43ff860a12e42d683ff1eae1b921ffc305097216b41fa8547110e04042a086dd07820f8c9d582e10c521c3c1ff8e270646054c18e8287004603ec09282e30fa616543d1896a86471a042c383232162106c6729347024e20469ad809e87ff1c3c8b390b507fe430c07d812487ff1a0424f83ff09fa46d210ac55f0046106c0a9809504291e1e07d87868a8f25bc2a3461b8c3614422a3c5ad0dca0c1425c8f570b5a151c3148f168fcb471c09247d3a20a486c41247a38f4a1f4458c89e715151e1e92082c7047207ea10cc15304324d1a03cc08f046601e23bed3c70f4d0c6e9fb8f9b0636379239cc61d237d1cbe2218fbe84ab09546ff46f991f637fa363c2c70586182c0fd46af89c6066230ac9772721150680586e089eb0eec2b981d487f71f0c163427da3821854163410182020fec271828482032d1c2d686e5060a12e42d6827d0d5e0f9c08085871c4e13d40a9841b03da156448686dc82030fec2718a750b5a150418284b90d5e040413e869d1d3a000c2768f090e923c6a357ce3b04fb0c1425c827d01fa221a13ec3c107f6138c18284b907ce16b444390090d8e1b741b386af04fa1a049db92ed06721e1c092427d860a12e41f383fb09c640249d5827d0b5a150453a8f168d5f0e8439c43fb87f60c1425c83e7110e12d4804869d159a000c3f482e50ff5178e1e087d287f7221c2f186af0b5a0fea30ac2c320fe41f430a81fa8d8f03f41f381cb05020f1c31280d11a961df2357c305096a12e2328c281078e4d2a2f1c887060a12e425a80848b5f127c9d6454b9a2605cc80887a50cea152c2d788ec897303a436385288347124c63e40858b5a1b94357405780ae0212074c529001e19440d185ad097203a41bc80a30dba221c803839b00361a74001848f0fc903a62f186f9090a221c08687ab197a247c07445e38df22d1c3d185e28973003c294865103461be4397881106f20f0424c869b077615cc2cb85cf003a457c3ea82f702c21c9c92884b88e5f14a40d1872e902312145d8472f8ae61eac6d946af882e1aba37cc5731b6614c457141a3891e068a344c7a7285915c60928123011a157a0d1c6510ae21be429488870d120c9c0d18573090a1cbc65641a386f2068c1bc8573090a36cc28b92ef22be1f5424981610e4e070c09c81d507762e6a401c53117391eee04181e08c2f12144ec45718df214a424586170ae21eec28b8659106e127c2c385cf109a1f523ddc5710f75185e24586170bc6200c3d1c7a31021185e40e80ed0bc6200c28b848b0b9e20443ea849f0d0215cc39391b5027207541dd8617143920761ee859703c61cd43ed85ce9007)) (q (ReplayFast.packedGroup 6 0x116c25580058b2e16c43d787770f4e1c9c1e98d2724ae064417480050c7a400c9ea8141014a1edc386886d0059001602c808510d2400c9ea802f02520514052800483bf0ba40278a3a803f007c02784fd0a560a8200fc1df064a007c174854113c9007e00f808505d214ac5ba401f876215cc1e98597003e349c2d8835102c21e9c39391d303a9077e148804f077a15040ef43bd810a14ac55e4291809e0a440278573077a16c42c9854115dd0ef63d3872727be0ba455043258a2e013c19282a18ae616542d887a50f4e1f4439383bd20360a821dec7d1010a406c55b43258a2e163428b804f0522165c2b985b10f4e1c9c1924291810a0a421d6c81b0ff10c9640d93d485434f7c56b429185d22a5a104c15d039a134a0d7c5870ad2115411d41a3890a25f2027c04f110d057e1ac8695146d04ee0da8cd2809f04ec02784b9075a0b4c0d1413b809e04ec17382910b2a12e4007815f0ac606bc23e8bb0835f09ec23e8bfc82bf2ea48f38bf6809f04ec042804f001e057c17381af0fda17a41508c60835f04ec04282e702be013c007859d041240e20afc0850276013c007815f077a06bc173859507d90b9e29c82e6835f04ec042804f001e057c1de84e30d3a16b436e82dd0cae0fd491a873d08061214632415f835e021409d804f001e16b432b8325090e16541ef815f19ba0f1482f875f0faa1c044e98d951615057e372815f07e9121e19280850276013c32b800f0b5a138c34e83f5078a417c39e840309261214629440393161f544e986971ef6089c2428b0887eb1a7437285d0864b021409d804f0cae16b41f586e51e71057e35a85870396057a167c391212d06be042813b009e16b40d782cf064a33741e28b6720be0b9458e43258d6a161c0e58be10dca057a167c13b010a013c2d682cf078a417c19283ad890a2f42192c0850276013c34b851f07590b3e271869d0cae1b943488ffc835f1ad42c381cb0b5a0fac37281af07ea057e2d4931d02fa14e424f850d22b243841c7861902bd06be271859c809f161c474904301fa0c7414a82cf0ab605ec0bb82ad035e157c20d804f24562922173c49f07190b3e4749043052a15640bd817704750a869cf8209901a1f52102c5590409068e5c0847d16fd04ee1048cdd0276068c15082e7090e2eba0d1c20919ba068c09d897f05d226f2104c13b041216542438cb90a3e1952150c487190508260d181c583321a6a09dc1a3038a1654446813b010a337436c899682770214104813b090e30da09dc595010a146498d8b7302762db2104c4030d3507160d1856d038a050c1b485e0838b0ec404281c505ce0c945b641c5876202141928994834712e40078547038a33740d18c67176e32e41048c028347151c0d184d50975068e2a384b9038a15cc2d581a2838b003c15082cf038a2f7a167c00f059e0d4c2ab42cf8b2a4c741e6839902fa4c7c2b985e1003e04e428b92fb0a3a0702150c00f059e0a845ef42cf8a962edc1678c028a97152c2abcb83059e2f4a2a5c98b0e5618f22a3c4b9001e15069ef87270d11147604984b689ab12e423e8baf05a62fea25dccad0902325a25cc31d0509100e2c88995027626721f6cc6f23ce2efa0d1c1a306460fb46038cdd18062d948368f630f890fb619181a3001e050c66e84d507da0fd62428bfc87db003c24e84bb077b12146004323834633741e2905f0a3a14ac3f383ac838b320c0e2873a85432e4464582a1189107165c889d31891068e18e904301fa05ec0bb855f023d05ce63a901d188905c634986b082ab1b7491a413b8d26262c3cb86c081b70a542b880fb0abe4b3c01140858ae60c1404280e90b560552042c17302760ec406d8085064a15cc1fa413b81b6015c04292eb0d79036e0b882e902e20c1402b813b02e60ec41e981c525d6165c25581910ae6068c2d780db2002145c19183d30b2e12e41f6417380ae04ec975840281b7165c4b587af0eee036c1b8938282e315cc02b92eb027605c42a581c50b2e05cc37985b082e71e9c39387a52022165c255830500ae06441dd81d703aa02fc05b817307b20b94599417383c6078402c8129028a1c5c37488b502e6238a0b8c1c5060a015c09d92eb03220c9c0b882e907790c8e02b81510e4e1cb43b987cf2706214c1a88322877b0ec41e985970ae616bc80081a30b2e0f4c25583bd042b1dc410a8772877b0bbc06d42158e4e12e20d1c2ef161d05c602b813b110e4bac193810d095605c40d183bd1a361f143e686fd060a015c97585730b2e40440c882150972078210ac3d9042912e680881e303ee020a0b8cb7b172e21c42a38170838b015c09d888725d604340a885ad06f602642ab85c50a820ba41e985970ae616bc8008161038a145c2d887af0eee12e42b745418ae6165c2a585410b62145c0e281610c0a346c3e2901103c20f6433a8c4a8c0b19d464845418f4e150480a8d1b192205cc627454b96f6152c5c945c5a5d6402a2abc057110e02641bd813b0b2e054429c8327038a05842ab83d320020ba42d7d0110ee20ec41f6856f8eda2e222abc05725d604ec1938541093e14e42cb81510ae616c42a381a3077a155c8da89228aaf19a435f88a30f89151e2988b8a8a83165c3d287a72022405480081e107b2313c8368b7a89171c3c1a74403a82a105a1ffcad113162bf21fac5e515a1) (ReplayFast.packedGroup 6 0x195c1ea8691252a1f5c37d83691fa610a416e8bc287530014026904b19f619a428b8a1886d33094609834986be28da11ec23d075e0da40b4856b06d20ebc82d8af0864b10b4093423d93e20ea411e832509060d2211ec36907aa1a442cd9295047a1f5c37d8a3705ba2faa1d4c005009a14f42d38cd686930b745fe432585ba2fb2191c0991c050c3e1878b7707aa1a442cd92950fae428c1918b75093a146c2778b7308522dba191c005009a161429e9139152e07e45b6430f800a0134187923707aa0da41918691252a1f5c37d82dd146e2d82191c2dd16cd0c3e1ea82e115461a4494a83690fae1bec51b8a9a85c30da4430429b85362af43368ac2853719bc470429985323f7c7c586a91fe10a668948fe10d563e32108c00518562b9414d8c58834b08440d284491f4d07a60f48b550cde2cb20f4c66d0ce62cc20a2c0051ffd0466002899112c243e44ee40e9800a275423f89dc816b00146a04075987630cc9828c3e80df4ba435f4057800a02d202ac005266900a60028c86801f01c403a8e3a800b00141928056800b003c4438029096a0014242806f186e1484609402980de20d49f880050a660154443810d00de00a44ed4055890a221c02a806f001e046461d400580de221c00280e880df01bc2998145000a12141704145864a01bc299913680df15cc2ca85b10f4e1c9c9958145110e0014007932313e612d40a9400f8b2a003c037407f86de01fa037c32300de1654007c30f198a003a037c349064a07a489b85950b9e1f543ed87270ede15cc1878055001e16c428b9411027201bc14c87aa83d30c3c00783250cae0c140ac8e71090a07a21a4c2dd064a295c2408a52864b0014443430f910e001418783250a5224144f7432592060c3c443800515090c3e18785290b2e33141878323910e00144c0430f910e0c3c2b983dd12510c3e32c800505c3124c52e42d1a632255a073c96301ce2ad2150c8af0541039e07380e315e90a9e1c180a285431fac4c9429185be0bac1788b0083d304f40a18a6c835f43546d7807103d105de27286f082c719148b5411981a219141e5905481d3121451e4055800a2d1a027c019052101160be81c0800b00142d680450502013c1e18757003620ea027c493000a01144f882810ae6013c242805500360b841158c7480ab06bc1158922809f121456f40458b2a00142498573009e49740b180e902ee121408c80450036309402a8c52823315cc08c81af25821a4c3ea8cf10e4e03841d641af891e31420bbd25d0ae6058c0748595000a06bc55c8ac70542006c02ac2790ac5013e2ca8005061e0f0c24985730b5a013c66e888320be05dc32b869d0dba1cf431480f921aa187c41d80d1227a015400d82d1054e09e420792010ac60c8c84f8c5518ae0f7c2278600861f16b41a443098b12136c46184d6828b16542b9814485430a8455c42e198b617946224045a4ba15cc0b180e9008a2ae429486591849011692e857302c60a8417085e911720112170cbf10cb2327a150cae70bd22b1a0bbc3c307ca0fcc71d817b02ee06c4515429186f625244a0423ba38e047a00fc01f047508f628d86f482eb161c0ba406f800e01ba111c4c7011101e607d80788433166c9844025a21600920fbc6830431078e066865083bf14a45e440e9860a03a20d1c1350605050635a88ea810b0f2c31b4077839a20fa037c00b0809016635b83d0809f27c40074045a79a1532002c005092612145cd4005800a011424c89c4808b011424a804e800b016404c800506fa01142d68cd3079a15cc1dd823d0752145c09c81a280b301642d686290dba3caa02cc005008a016404283c50b1218a496c83bb00de0b942ec85730b2e14c40d185b10f521bec7668309061d01be086804f090a3092027c531005101160a081df013200141be9235048a016402780850b5a1b7466983c507c601dc037804519be15cc0d78ca30a2e123c0f141df809e0b945418a870d260f6c2b9853110e901be04c827704de1844863806f023e18841709402808b02641e282e104460024003804526a5016602c89e500b2077c2a08597010a203c3d287d125822db20efc04f00b202142a08a9680b3126402c81df0c2d078e5448db325f22ab20efc52b00b2078c042854103bd078e24a8059009e0214014854112a5077e24c8998801b00340e441af891e2b7208cc48f184501660028119035e077c02c80850c9e145c2989301194a38dc172813925e218ac81d862880b3077c002805906fa0b942498b4880b300141e2913103c6077c02c81190a2e02141f0823d013207dc247858b100908f62b985970752071c09c8161231613d20fbc517047a18a496c82530a622d220f1c119009e077c2988ae083bf14ac08c40598232147c02c41af8232021429584851869068e2cb877d0b61051658c897882330464042804f0ae620d44f18823090a2b2a08cc10d0051016629585311941001602c800503be165c07083d303c615cc92b83b10b2e1b0a002c005111600140a0811905d2068a0a0c04f0cc904a63f98bda8053165c2b985b11b6600a2002c00500b3124c2428c7480531e9480893b90f4e1c9c2b983bb09ea501c05f812920220f840fb8028803f073c0d74005800a0ba424287de800b016400f8573028212ac24780048283013c174848f1539016600f81df0ae6))) (q (q (ReplayFast.packedGroup 6 0x9a6001869305a6285c5c18b6d17120dbc39f4063842a0f7c1f2835520124254031847705a6120c1ae4063a46e195c1f290090f1a03d407c90950f8e072c44183c312020fcc67590cb00c609b479240638c6a0d9c28a81af0d3a48dc32b85a71e4a420c13490b3254a116415885810b6a107c031447787be0b4c5cf8ba327ce2dba1aecbb1176a4f9c5b94355a46e195c1a4c6291e490c3e34887e2854f23f4153429d88fe4e7c3ea901505a62e9c9268bac847b011c0934215847a457414e9237212a08541a48691090641949998bf0842b30045fe928b0f8a1f4410a423da46e0c3c1ae823d004a11dc1aa87870b3e499a23bc23d06ba0094187923717f614bc23b435d86ba48dc5fd848317d50d761038517061e08f491b835d145a11de926866d0f961bec3358bd086bb0c3c11e923706ba49343e287d1203a28921aec30f09060d741b1873e86bb48dc5e6430f853a425411e9237180e28cc600852f17b20d8c34b901c853b08f424e829d246e0c3c516848314510c3e1ea8373061e4f043ee87770e050c3e0288bfc853b08f414e835d246e0c3c5ef853717b614d423b430f847a0a74187835da46e4574517430fa46e0c3c28b853717a62fec1ae93c10d2f1a4c714430fa46e081c1878bd106ab11fc5e7430f840e0f5491b81db122a1dc43b987d10e4e40745fd830f0ef21e2c1aa8c010e0e2f1214ec23d246e127414e8025144a081c28b835f0d261ac43dc87d1203a28b214ec49d246e0f5434b835d05391a5e3b78bd08c671a4410c879720c90e1e1b18386893b48dc5ed848317b911de91b8bcb0d26195c7f284951fb908f691b86570ef607ac11e85832606435423b8bd117d22ff44c586970faa1f5c80a86fb249a28dc600835f212a2f7223bc69d069212742418bcd0d2e15e423b8fd28693120c5f6423d8eda48dc11e847f17a108f691b877b08fe1df45ee823d17fa14ec1b28bc506a60be43198be8847b48dc23f877b0efa2f741ed8697047a1f5c37d834917d11df63e38cdd212a05845fe879318011dee91b877b0efa2fec241877a8f0f11fc5fa477d83d648dc29e82e721aa1a743be8bd117aa1ecc7e2477d8cae0c8e3498fd31fca3fb422283230c511dee91b85a70fde2faa3b7d361284e1c923b6c1db061e48dc2418be68ebf164c0268596870f1a4c1ed866d0cd638cc1c387b8801b047400647578cde19b45ba44018a4e100239ec5c927351cee7478ebf032a3e3a1f6cd03198e064c688419f9dde37040cf8e6e86db412c33485e907da152c1b686ad0d2618521d7c04d09ca0c142bf83ae8e6713bc30280ed03bd08a6399822906be0fd435b473380ae1992395c6911f890e8e2a082e90a9909d63ea87db19e21c9c80a8735249a0e8a11ac1b10469001600282748e2f00146bd4313800a0c4a039c00500e50136002804c8e03001469845df800a177a37ac005217d1bce00291648dd3001457d42bf800a0afa114c00504511b660028d8e8d87001446746c1800a27fa35fc005143d1af600287fc8d6f00144d946af800a264234ac00516d11a260028ab28d0700145184679800a303233ac005196d199600289c08cbb0014658465b800a2f5a32cc005183119560028c5e8ca3001462c4643800a313231ec00518e118e600289e08c6f0014634462d800a2ef230dc00515c9185e0028aec8c2b00145674605800a2b02300c00515b517a600289608bcb001452c45e1800a324a2ecc00518f517460028b788b9f00144d145c5800a29022d8c005184116be0028c428b5b001453c45ab800a293a2d4c00514f9166e0028a628b2f00144c14595800a2e1a2c9c005178116460028aa48b1b00145d94587800a2e522b9c005177115c60028a108adf00145ab456d800a2cba2abc005163d15360028b0c8a9700145484547800a2cea2a0c005168514ce0028b588a6300144b8452b800a32fa294c00518c514860028b508a3f00144ee451d800a253228dc00513d114660028bfe8a1b00145f144fd800a29c227ac00515e513be0028c3889cb001457f44d5800a32aa269c0051939131e00289ca8977001461544b9800a2fba257c005174112ae1dd873289330f842d187790faa1cc458b81e10d1e1fc224ac8d12109124e9479024891f054434084da890f1a0418444859f0e3acc2748f8089030cfc736447d832639da031c00319460cfc7308e671cd212bc73580631cc5113e053811d243d103e140864320a91026004800703c6042a202cc89090631f2201c38f1d8d0fd60028d4887db10244808005203d0f4600289ea875f00145598acf1582397457f43ad800a01d46478005189a013461083db000a4f9c64940eb81d607821b4c00527390c3e5f9923715d108f681c9079042b262c5e842078b0644e20fcc6df20ed01d6174807482d3345c400800282370f4c2bf83b1002e08541034075847a01d4002816926ae330c08d923705ba302a08dc3d515fa08ac1874075800a08f41ea819100ea31044568c4316f21a442cd929502361f543ed87270e6a0da456089f105ba077a03ac23d00ea0ebc55f9237075901d636f83d50b36342c0fc9077199e01d21ded33325290da61df857f07aa0da20fccac303f2306a1b4c7bb19e10c3e32e8c6e847b0c3c11e8005009a0da40cc8abf075f08ac60b436983d627c486a869d06d20eb616e8bc686d3) (ReplayFast.packedGroup 6 0x1bfc0bd8559031211b409b855e89031874869447787c60fe415383df0726028c94192f708ee049c20580f701ba48dc8b380250c9a094223bc3e301460fe41c982a708160f7c1c8923704da025450284772466062494d447787c6009447e84811d1e123457c447387c60fe4153929907be0e4491b847308ee0a542c18f1100461bfc2ac867a88ef11cc1f183df07f20e4c1c892370842107c91981892536281483e82c888e70f8c1538451812a08f220dc041102106860d08ac918b90f7e1f182a707f20e4c05183df08170b0c130812487bf16fc1f188fd02b213341f188fd02b248cc1fc83930e7248dc91981891d4e3c540a98f070876382a1e3c00d0249097e2c2804c84af1be46d8825f048e095a1d6c7bf0b7d0ea61f08050874f086c8a8803f024d0e8e27282250d810e3600284e4870f1e44183804b202d0d764e38c9701fe32921adc41d0bf23b121a6cfcd08763eca02cc6cb215e016441c43238d26194218ec6ef1032146a11bcf7d088e3e1a10bc3c7046e085c45382a28557105c1c282aa86274bbc8af900d0e6e1f520c9cebf1bfe064c747430f9be20b3c2208de4859f113439742ad9e4a370c8d98f0e83373c6c6e1819b1d4506767518f1b033a3bc2096c789025a389c903429d8aa23d4a142d2ad23d109ce1b9885484d345b4825425d89ce13a475e42519d4237040c98e6e840b3adc21d8eb483f71a742a2800283432b240b28aea8187030c0fd819303423a720fdcdbd032e36b20fcc5fd082907ae23f8c9e835f0e9c1ad417b8aa61eb20bbc84b260504ee2c1937d257103f6297838681df0dbc8ab405d87aa0d3202ac3bf0afe19bc03740498b4a14ec2dd4005800a0f940268045009203f425a904306ce0154033809f0dba334c1fc8261234901561428049809a1b7432b8005009a220c7f78ff90e7a43f2002c0050275010e2f082dd0cf1001602686e300360abc1f380fd01de41f483f800505020b0c87b917302ee0a3c02281db021a116c068941f04ba439c72b8fcf1c3e37fc02e80a5004e01540624005809203bc022804d02f641f484880fd0dc6410c25a80430f8606bc7988e9505d2001409e85b081df0124022801b0c4a01340bd81af05d203ba0d7c5d10b0e410435f417b8bc20ba42c94049809a01241f281738dba23f2024c0490277195c09d4049809a1b8c0248f38823f407432140ef890600a202ac0ef0e19012683f907d01fa0f9c28a81cb00920a0481890f710b6257a024d04311d2156c2a7907d009a011400d9091050a019c024809f008200ec2398176809312d483f907d01fa0f9c02686e30092047c1618261237a1b6402a8f98823f07ec30980551fe9012613286c6808b01140268049023e05cc32b89f1063a410c975817b036a1b8c0f59071048209441d14173823e4dac0b9411f8092011408f831d0132024c0d981b9037a0c4c1f28e3b07e607b410284b6823f011408f81730cae470c1d64173808a04ee02688e6823f011400d8177008a0124026811f019e032415681731c75047e0228049009a047c09d8173896e33741f286dd0a7e0b3c1fc413b8036011408f80fd0cae33741f281af009204ec20d853e82770f94026813b03da22cc0b990fd0e7a44f444141739bf23f2c21f8fb08093006c022804d009233748e1817d263e0e34371865701f203d42538fe7100e008c702887308963eea024c04502e6013436e804883d703f48fe418385b20b4c2a64049a46a01220b9c045075a011402686e3003605cc0c181eb0392409c0e3812b029a05ec6d782ad096e157ca1491df23c2175a0f5c31d01320c4a0c1c01b008a05de241848d0cb905ce1bd80498d3a01543148ff4808b09a4031804502e607ac03192370036195c86a80490a7a1a743758fed1fa618a487480991f7210fc701417383d6018c91b801b0b064c0c32b90d502e618a404c869d09060c3c7e984431c0505ce34e86eb1fd9011629d804481b3120c2468c7e809348dc32b806303d6435400d869d0092321434885231fc9012634e872b0d3a0c8c625401b853a09a414e821500c6006c622804914a631d42cf817702e631e471e840b131631dc3ea87d70ece24c460e818320ee1b7c88683a901b1060e14e806318ea08542d381cb18e611442be82d30de22e2c24d81f9276e050420b4177853a018c63a85850b0605da0b9c29d00c631d40b9847f18e505ce0c18181053a018c10a85a70396081c2af84f90a2a15a416c8455167e19c42564049853a018c00d817d18f2058491b86571b5e31d434e863318ee14f4103817280370a742d381ed0736018c10a82dd01b231d423f8c7320ee006c36f4045a46e07ac98f817d06ca0e3407a87ff094e008c4038045038e01241bf827323e60d5624a8510853b0a7425c8355095e27c42cd8acd0bb2013426a8651122a40cc3b943558ca2013426a84d305634e5c836429d809a135414e84d3273e1f5480a906d0bba12ba14ec2dd0bb107e603181f902ef08540318269273e1f5480a817684d30b7410a417798fa49c4639417398f205cc63a8c730b321a443ea857d08a23f4c0bb8fe481b30b741698b8a80c70d543c680f501f21f1c03181810a261a940318cdd07ca0d54804915d02b21e3407a8513012a48dc32b821507be42543e382690d1e140c36982070fae009414e86fb01b21ab416987571769)) (q (ReplayFast.packedGroup 6 0x6a42cb801d067a4d8a0b6c3d9076e0be41ac82b502d906a61bb831c82bf054c2f486af07c6061c6a2851d25d6173a0a9c05100bb19941d8822900b9014635b81530d260f6c36a87d70df6014434d8cdd0a3a0d8c3f084c680a3054c1ed86930daa1f5c37d805126d6173c0af84c680a30f6c28e836300a1068e2bf871b0625066e29d92b880bb1994379805d02a7167c28f4135815e0eaa087c3d90ed209e40ee40db87d601d2061c6e71aa502c6143867f01620b0c83e907f086d02261f192f707860a04831808901860a8c133825b254a103c16240c38a2a0f8c97b808b078602247ab906306fa01e40ac80d101b6043c2e6870f004a0a041d581a320ce004c09881ff0e1e022c06185b30b6a205206dd06301120df40688025019a01e47ab815905020f0c045923707c60a94424826704b60b14161885d0e1e03ec50283ab218a04d406d410f804a48dc323870f0d723584317911d11ca04740d180db9d36030a044c28107c6145404492eb01b6043c8e340db8116145404492eb07c60a041c59063078601e491b81250e1e03ec42083ab0346036c0a981c10262198ca19818e82a722ac194920b0545036e07b82810b6616d4093856901a221745a2845881130f8c140838b20c601e497b83831d2e078c46c8157140a03443d891c7273200948e583ed126501e61f180890502418c28a80790a7a036c1c18e9703c628143f240db80f214dc04585b30a7a036c28a808920c60a041e1858107c63d5c67b840b0e1e07fc07b873907564a9425088ff0ad224d41318a0c80f302248318281078616041f192f7246e01e42d2849f257223fc26c84d7065a163c85585db01e2225c1be90c280f3160406d851501120a041e183e325ee48dc0a9819b031207dc7ab80790e1e0eac25081ff254a06a447f908309ad07fe831828107861704916884683534a940d441f78336036c28a808920c60a041e183e3070618a474b88d9085a03449ad81a991fe0c6a0cdc0db07c60224830862925d606842e0810f8126047445b40db87c6022414080db20c24bdc1e192eb071614f42c085150e1e0eac2fd84a1021e03dc07d887a81b7022414083c30b020f8c28a80db0b4a14dc24f92b911fe136426b8321085d054e39c827c81b748dc0c481531c163a8474f87bd1d4502261f192f7246e036c144915d011206240cd81531c163a8449b8e9e833745740ff91dd07c6036c1c983f3033607fc37b808905124bdc0d4812300762334163907d0c923c8a0d4c6f705760ae4070807b22ba1a741a88289074248dc30f81a9140a02541c1866703ee0fa20d4c51722ba062434e8e27253604e4266834d054e06a46c1871f0ed640443e88cf507fd07fe06d812505764574330819f9e1e110c6e1419b8112457406d9237033e049415d81890336054a0cfc29d0b02457491b808907c6036c1c983f3050e067c136866119b206240a98e0b1d3d067e46081890706088c7138a05004609f4034862919b2054c8828a87030e2cd2044d15d07c6036c1c983f3050e0e8497b923725d614f497c829d0112023411a40898112049415c86610c52067c0d0c2cf061d067e34e8003220a1fec5938b4d1e862a1a0bac37d2075036e1d3858101160f8c97b870f01b64bac29e87ef053a136c26c855d0b1e17f40878687075641fc1f8903b1ab5036e06d915d074e16041f192f7246e06240ba80190016389c251929b01ba0e44180812707e60e0c13082c520fa1a1c7a04175a2ba48dc0c480db074e1c3c1f192f7011619342c081751eae067c1f8840b0e72281404a8127008e145412b908307560c0c26f419f804a19340cf92370312009404a8a0505860b2413291c120fa108411d8205091a06820bac70f07c60e2c0ba81ff043905d68ae92370312036c01283e325ee193434e8175024e048c39c8a05008218a411d834d04aa193443c4175a2ba48dc0c480db07c64bdc326940327221ce408e8a05008e18a412b40dba2ba1a741d383e325ee48dc06d92eb1eae199c0c48e2702ea033c2af8a0526b604920bac581024e4d6c20d817508da47ac39e857481b708e41d3858101160f8c97b853d01b60a7426d81cd0a2a0f7c47c868723d221fc83f83f1001a0b2211cc3a707c64bdc1a5829504724d6c20d855f02ea42f48f54295852a33dc2af867100450d2e8ae92370312022c1d383e325ee073494d84a307220e941f9838308161ce41ef915d03121a740a9800304aa0d2c08e84730b66030a239c189068e119c841825687bf42f48da86270b660d3a1d3c3e325ee04e48ae869d0006360c348876a854f1a4452689fd147e4f3453d4257926a08ec0a942558d221fa211dce0b1d41022e1f1928301460fe41c88393054e0df41ef8255011605240a78a052722500c11d408ba5060f8c97b80a307f20e4415383df04aa19341be862911fa373c0db83930dda484c04584810c7e21e45b78b9d0a922df212ac0a307c60fe41c882a707be16fc29e81bd024e482409280e10a760df433088fd25ee4a0c1d3923704ae353c308863f04aa11ca12bc66107c623f4327849b1b4a095c24e84ad02862cc2256d1151e7912765468b53165a3d0c5aa449b8c9e11cc4888dca88ef24d4882847396922a1c59a86cd16950f7e78880db0b7e15640da81bb026d0a9e1f183f9072248dc1ef82a7253211cc23b85831e22) (ReplayFast.packedGroup 6 0x1f40eb80510336069c09c933103521b6c09f41a98476075a0d3c1190116066c0eb8051202e1a0424c813f830e299207fc5370b4a41cc0d4408b83ae01444fb807d01162b9c4e18ae1027e03fc08c81f715b904fe028923303c5022e02889f700fa075c36d808b1572105c5708407153602ee38882b68117075c36d805113ee01f41db8cef027a15f40e88add07fa2a6c05d895901160ada03ec1d7034e07fc0ea90951572075c0ff81d5212a01444fb86db0e521c8c39287d1082e2b8409f852f0572256403e8a870bc60a1a15cd0950db6022c143c2871555075639287d103a90ade24881d683ff1c943e882b703fe41bc56f41ff852a07fa15bc1d703fe1f1c0b085a70e521c8c08c915d03360adc1b192b900360d7409f93be856f075c3e3805104af150c28181fd033507fe39687cf03ae01440128a65077e493c52f81f70231069e0eb87290e4607fc9f281a7199a19a437d87250fa2014484a8257056e4aec53042b783fe075c394872327ca069c02886fb199a19a484a82570e4a1f448088397256e326a12bc9f708022b8a0d3c1d700a229946548527034e05840b387c715cd07fe39687cf0e4a075c0ff86db208a066c3e8901d193d07fe182825700a207fa12bd23303ad08664888e7283af01442cd80b5098e006c30d819b03ae1cc412b90fa83af02d4263804d2066135205ac10d005d01460eb92d70232014402481d72466193c4888f3c80a3075c02880b5098d01460eb80510c36066c02684d525ae4f3425d405183ae02d400d805083af075c0f5c6db009a00ba0ebc19b03ae33740f582b709aa169c3e3816113161f5c85182190fde329215bc1d719ba07ac0cd82b587b60ef20f5c01b0f3d075e0f582b509aa075c64c42b583d61b740cd81190b4a14ec95c8add254e12643ea9307192d07ae0f580ff9b0e0efc0cd86dd146a2a6c07f92e712b21f1404487d125b507de2d281f6854f09f42ec8119260605b214ac18703350a2624f91ba81d716841e980eb1a390a1e98b819a84fb09f40cd835f07624e8482b427d850e006c1d88adf20b60d7c0cd42578b42134a0f1d27703121a747058ec08253095c108825502520a1c0f18c788253116c24f8537025209f4143c22b033509f65c58c1d0796121a094c537093e169466a87710e4a09f44358b8b0afa243c094427da466105c22d827d183a30a403a85c7004909f613e82e118f109f670c819a8423084413ad15d0231096e2d183e120221f449dc86d52576058434780f10e15084612b81db095e177c182825b0422176212dc5df002a166c9b3819a84af4d443ea81d58b460f840ea86d484ab1b6c11dd233023108e65f88c7d00f2273211ac3b30ad508a600d89b6844f1544a1142239b521124741421d9d0a10ec74141ff867e24220f1cdb503350776900940a83ab1a4c0cd41a98616225c8e6419b8ca20754622819b00362b1c0d483d3148e04648ae901918a907560ea81e318a10756328858303aa291c08c85a522ba229462a927d18b5066e0ee8c450ca2066c62d86db135207fc94182df179907fe4d482eb16f9066e1df89a903364f44628419b83364fc4563419b8ca2169c95c819b0232291c29b927d18a907de29b92b88337169c0cd811883c711fc62941dd85e626a20d4c651035231440ebc58303a906a60d48c5283ab4c0c08c41a987620f5435189a9201e0bbc07091fd166905b65298c45030e2b4a0afc4212702107a0a9c33f266230b208cd2770ee903a691b8004818b408c2fe841309a2114c21040c187ea007205ccf8508763dfa052d0450f8a1f4432d901d0a3101fe1d18604802b0054017405d87861c4a016c3c7024d005602686dd005a00741e1804d1106490c0518379002a077c344865b279a19e200ac0a306f2013402e80150c7901761e183f9079a028c1bc92431106013491a805d09ca16bc409853280bb48d403f86050afe017203fd3cd075d01763498e5d254e15b439987d70fb2089c3b38751056e0f5a00ac659002a14a2016c10d110600b2017c02d003a0fd4017865900ae02942d5836f044a04f431e805d071202e43ea872100fe14a4191906481730fd432c83b70e4e1d6c17681d1062a195405d86692096165202ec3f50cb2015c05285ab027a14a483c87d70e4601fc328402f803a015c016801d005e02941fa805d0b89029666e83d080bb0d8c34983f509de40743eb86fb0fc2177a017c02d07a2007466e802f092e166a017c69307b6007424486d3027a1f5c391807f09a500b60168615003a0fd4302869306b21c0402b802f0e4a1ee417686170c361f8436082eb06da1642017c69307b64de2016c01d005a0424294402da55e007407180e50a32007402b80e507ea0f8c6a284ee803b1af40a985e90d6e02e4182801d0afe0efc37992a7030e09d200ec0b900ba03040a9851b082e18e42f486b707b21bcc2d186d519e21f543eb87db0e4e1bec39a93b9003a0eec2cb83fd01d100762bc86bd03ae075401780a514ce00b4298870d0bc61abc263848d26c6031419e801c817301740a985cf076e173c35b85e90de602e408c40c18dca1adc0a985e902be34ac28d83c50de6061c2d18db505b233e4678851d0d3614c43ea87d722be0df4393876702da173c19386390af206a41dd80c10b2d06a62bc8cf90fae1bec3ea872705b214c40ea81d70166)))) (q (q (q (ReplayFast.packedGroup 6 0xf2c012801304be44e42dc85a5009e01649de809e80b30134066802504be44e42dc85a500b1013e01e804e80270334026800104be1ad42a185a501f23c9432b8077070a04a4776400b8016004c04f4077812a023c38780fb00ee129c99640fb885a281409140f9809a1694066800104be0f2c35a81850c5200d43108095011e174c03b842d11ed035e066800104be01341e587ef0a7a0264049808d0ab216fc0d18309091e136433e86c50442052442f40cd8002013467d826902c5031e026825f07961b3c36d8001019a362c063803f0555033614f842d066e023c1c240c78246362c3bf4071809a16cc38786b5098213240a082db015a048a030c70f04be0f2c35a8019094613ea02cc04d04be16fc14e86db09b2016403082ef16a6171c546405980c22d04645805915ad01862978d9080b30dd41d4404f819a025401f804111220a8c00d91dd0c520a0410e82050cae065c7ee4045a3920492000c00104be07540d2818526b207540008ca30035000609281d502c6013412f810d07960a3c35a8045055e022407b80fb0e1e01c402c80011256008c0639303024e1a7400d8f77034e04240c286210c52180c2ea85d30c220914027868b08b201d43678f030ad21bac14f813300c20bd43aa875321ba1d140f9822f1e89031e0008045009a022407481d502c6031c1c0860703fa062428094390035031e02280fb01ee008c02c80710e1e0f2c14081d502c6097c35a8d5d1cfe0b0406380770a85031e022807101ee0a0407481d502c601341e585cb0ba618ec20a82a51a2a07dc10781890c460742000c05900e2011407d870f01ee0a0407481d502c6013412f83cb0d6a031c0ac84091cfe008c00093e10ad21164317841503ee0a92063c05900e2011407d80f703aa058c026825f0d6a4c0c4a481271eee03340848209030a34dc310405980e2011407d870f009a0f2c07b8089050203a407081d504be15642d285b3215e1b2c0938641085a0a7c02c80d7057a031c09b812f037603e47bb826f08ed04be413826f1a1e07ea07cc94901f1031e0c481b51eee09bc097405987960e6417e805880e3011407d80f7009a022407481d502c6097c1e5853d0a6e198408481850c42174c22c818900e216cc3658417099e05b2038c70f03aa097c35a84bf099206a41924045809a011429b8f770036195c0cf404583aa0114063810b00e204c20b6c38103f904c60b6801a818f031c093412f8c52042207cd3210c4103d600c8013021501160ea8163009a097c1e586b5039642542d380f501f2049c2de842d03c604c41cc81e703f21b3c14f8141025e0ce40fe8045070107f60df80250c0e22c20fcc25f07961ad436282a50bfe07dc2b4865f025e1a2c107832b037e009409488b083ef158422c8137065e480a098c1cb009a035c0988da683c70e6c38c903c83af013436d80a283ab049c0ea83cb04be465c36741d58bfa049c06880cd084106960d2801a83a7123400d401786e61a7c00b416d881a05b20e8c501021106a625184de834f006c11187a11b49068e7a681f90841068602680c08337097c2c280c0830310a400d40a5814a19e20b6cdb908863be20a9c6910d3504fe074802e825304a41ba837106c22912094c273140d04664318866821f068400d4109926a006a077c31b003502ee0568820811714d400d407d88f60d1a019c4bd08d5006e13e801b006626dc2448c74806700cc08c40518cda01ba019c10d04fa006c019822915a500ce13e801b0bb200cc29b85810b4a014493992b918e604a436f405183b6006c13e816c8067006c13e8c7703b609f400d85d903361a4c58b87d5202a493463e8585054d006e0eb827503ae00cc2d3807d00a202ec07789c30116150c95c8c97267e006c4e3408b817601f407789c308ca02cc99881390116075c01990950f1a1f1c0c08109192e4cfc66889c7173a085c25b41098066075c0cd87c70b4e4ae428181fc81df075c01987c70b4e01440128257257102ee04581d7006642541f2807d00a22994652840703a62e8c05988d920122fc416c8b4c8117075c019909500a2193c19f8159043100ce01981d7199a338c2fb813f00a2022c19f815926421884736408b817603bc0eb81090116043c2e381f70d35043e01981d70db601e48eb40bb83ae00cc12a81d7006602ec6668ce3027e484205dc0330176075a077c08b247e075c01986db027e01f402880ef067e12ac08783fd173a4f7c5b740ef821a00cc084813f011603bc087813d0422308a087c07d03ae4b4c2558be70e222e62077c03303ae1b6c084813f011601f41fe810f07c203bc09e85c7185103be2558b6f01de2e7a087c1d70db648ca019c109011601f40a983b70f0a04f41b781d10166068c2558ba30786069c5f883e30502427401982a304060a5c17b83110eb2043c0cd41a7834648fc04541a3821201f40a9878519de15f464c93df194a0dbc09e808b03ae09f411c83dd03ee455c6544153827e022c03e81d700a2054c61681a7133201e45e18c2501da068a0d3c13f00fa30b402881530116075c61280e5034733c4348849918510426028808b027e28e402881a3128e01440848a5c8347014403e93df14be205c0eb810d00f228a40d1825514c904fe04581a7027e01440d48a6514be4934954819a83530a5404541a783ae0e7415b413f8116) (ReplayFast.packedGroup 6 0x29605281de840b0b7c175869483ff0f9c98e81fd8d3a07e600181f78d221e620f9c1d100961fda080c10d020107be277852906a600a20f3c0a7020607bc08241e3844e4dc20edc0990c5107560038422836f3bf404a8f16833747747bb8124810b3c1c07d80851e55030e06183b128562dfa0b6c25b0ee104de348879e81871dc43e893c1174902e6026838c810b504c78a4061810a0de40db802f03621f1c0de862900c2169402480c301723c5c0b68abd182a30fc95383bf0faa405497392b9185d02e601780850c52018405c81bd03621f1c0db804906f2030c09b819b053619bc2d18c6b1b2a301c17882e5133e02245dd419b805e0214314806100920de40db81bd0362030c3278f26826f050c0b68e888187160480b849f127203c205cc1bd036200bc042806100920de40db87c706a2030c2d281370b46341459180b9167904de54080b91525030e334901703d102e6822866f0f961bec35686b30d1e1a4c0b69171166d018634e802f010a02e431481b1037a018400187fb05b20b943f380890fd102e631481bd0f3e1a740a086911fc1021601781b1037a06dc0429117018604dc85040858c52021401781b1037a06dc28a8d2f1cda3c5c0cd80b902822a3c1778ad88337066c56b82ef1519066e25984b11e4e117477e40858c52078c020802f037a06dc14e81a9033650bc0de81b103aa078c8ee81b7005e0a740d4819b0e1601d40ed9047010a07541fd41e38c5207540de91dd03a1075601781b1037a039a0e8cf0b03773c5c07f8efc836b49cc0d7c551109648a49b841a98082068c20f41a7834e04b407d8faa834f3f0c04a8fa08347160466d4061a3ba0182073c5a5053a2624073419b805e06f40468093036206dc0cd419f850a04ea0cdd2b90ab245340c6855f26760dfa0c6c5bf257215642c1813b23d21b1426d92ac8173169405c928082f705b478b417982f225a416c898682f30bc416f8b14826f06dc0de81b1005e030c2d381ed07ce40bc88b40c38b4e07b41cc9117012612dc14e8136805f0f4405a801d01860de400a8e41009a023401781b1037a06dc171862902f605e42c7818d21a634820c6c58f228610d4288417b8c9e0afc44f8f5c82f3127c26d854f0f3505167b582471ea1030e05a801d009a030a08dc015208a1742017c1bd005e0dfc1a885410a8e0f3c37a808d028a152c0d08533060a064493c811b0b4214820a2c1a106ca1b840a2856f0d3a148486a81811fb100be017804d0a6615fc1bc856d0cde00542a6854728121f143e881792796152a0bcccdd131615ba00dc44b003505de241801a82db14b400d4169892e006a0b1c4490035055e226801a828f149400d41418a46006a099c445003504be221801a825b110400d4129887e006a07fc43d003503ee21d801a80ef10ac00d401f8a72007a030c07700c101462bb805081f30d7c9d040f5825604b2073c53b02ed03962c4848e81c7047415940d98be64442031c0630009035e10a8004819b0e7402640c783364fca041c3bf010503161dc8898817316042d280f1093e405c30c84d921a6001c06240a985a60ba45f0409f8542039a04ac4470035007e24f889722e205e400f407784ba3ae42768fe080eb05a49e1407185020f0c1f183aa80c33adc7df84eb1f99013e02788df14fd013e07180e5163500d683f80fe803322143254017812a023c011400b839206340124001809a000400580170db6075c0de85be802f005c000800b0132033400d80d905ba0bbc2418b1a802f00040058099009a18a412f930323ba035c1e580cd06b6006c0468093011203ec00c869d069a1bac03a81471cfe005c0de81b3066a4cec79185590d8a16f200bc0990c52004e66c801a8017033402680010026013c00b803505020cec1c280610d8a002c44088f30c55002e0098017006a0a0419d80610d8a013c1c280cd004a000403886290016031c1b58eec80c3013c00b8013070a0334012841706d601663148eec806b195c1a48017809a004c8ae80cd0002097c1e580950346005c89c829d09b2220434093d3006a03d432b91dd0036336413288890b3900d60268001002e004c1e580cd012a068c44086810cfa006c027807722020e043038236802f0f2c02680cd000202540d1801322ba477400d808f0e1e013c02c801701d203ec03b81891c4e181c05c84a304be013435a85b321de018200bc0010026027c026865701520f2c06680950346023c12f80170d8a01c40d4842d006a0a8a054c00107960a9401ac0351e49005e28b83cb019a006c027802504be1b2c334801701b1027e000808f012a033412f804d07961ad414082831b1a128c0d785b30b4e42bc08580a90245016600086f700b20a04042c6571e490166000808f245a0134009870f009e097c1e586b5054a0a8c16d842d094615a42d984170701013e026801322ba000404486db199a075c97b865702f6105c33b86f7073602141c1869d23ba098430f401384be013400986db0759004e026825f002616e42d28059009e097c79281850c46183400181fb05de1baa027c0591e4a0f2c0268001019a009412f80130b72169402c80772272013c37b826503121a342ce815701ea222203bcf25006a0994680844f058d016602680010026097c2dc85a520fa016404787490036440466c4059809a0004066907d120e)) (q (ReplayFast.packedGroup 6 0x437c19b800b098606a206ec58101360d9c29b88c481ab18a40078620818f3ebc07d8fc8807300e411640c38f921b7c20a838f2099029e2e482d480fb0dec06d404d813236e40978ef8805b3bfc07d8f0c801f01342f785f3001e35b4237400f801e074c03e802d02ee074c1748c7e80fb01340e985f50be617bc2f8828f1d9e3cbc2f58efe805b030c5c6400f801e01340bb81d30bea17cc2f785f100c601f432e830701aa0c1c05380c701ba026429d802c81bb00940ac8af91d2639e442c40a784da0ddc1be8127024a056401280a704a2459c06e40d5801e074c2fa85ef0b9617244548089201241843298159004a2be4748407d82ee074c65785c90b9a07d2007c17703a605a44e78169003a013435d85f30bde235c2c1878f02d205dc2f785f3003a160c46b804d0bea17c42e4907d00fa034c06a80e32826434c007830712ba27642d192671359038e7e880fb1f6d0356337899d06ee031e9f5900880fb00742dc85c90b9a1fbc981841113b21e7c34c866d0d223f5c07d8fbc809b05dc0b485f100fa013400e8ccd13bd01360e980c701aa013433a40d5818e01f40bb81d30be2333465940c780fa05dc2fa85f30bde17c42e4846f283e031c66682d520fa068413280e3058e2224600407d82ee05a403e801d018f0134295407d82ee074c0b485150be617bc2f885c9035a26ec0c288d708d60934237856708aa277c82580c701aa4fec03e899d0076434c4ec867302f106164eb8585030a0ba44bd41ad82ee074c2f985ef0be206b4364820e835b06b436f85f30bde17c42e48001082a0e3c1c9907d05aa05dc10882e905ba2d8a108c2c5125e06820d6c17703a617cc2f785f10b92101463f8001018e10542378b8f183e0e3c1c9907d05aa084416482c501c6098c623849506b21a4c0d6421182ee0b4c5ee420f9966235c78841a1834203ec0978dda83433e740b18de68023020426285c9034200448694209841236fa106cdf302c604bc7ee8fa9235a3f02104c1631df908167028fef025e504c7ea41ff83fe03ec0978de283ff37bc0b18fa483fb058c6fb41f99b5e03ba0fbcfa91f3e04cc6ee405b8b4a138402d9370826b04d42b441e7964a117c0d4417982f23e840978dde82f3058c0bc41df8d3a000c76e8544835b375c0978f828343172c20c8458832f05dc0e98c7e831306247d681631be9062604a81571bc50596783814981f63c520a0d209164a049a09fcefd01f63c2a090c04d0039044600281210c2a0134088836307b61a4c00283690faa1f5c39386fb2662065c3584121800a01349f88110822f15fc469411189ca059431e4071822201c40bb8a6f0f8e27ec6da8a4a822316ac08886bf0b5a13f42cc81170d0609ec44d82cd0d8215c41f290090ac6171208bc5ab0b5a262c3eb90a3027e1ba40c08141066504462d68025022216a40d0858b0c8a171410687d5076e16ac1ed82f906b209fa088c5ad056a16aa038c07102ee13f2038c07102221e7a038c11102ee252c0c481cb07ca169c98982eb143a045c3e287d1024233ac28a8070824340e45164117a12a4a2c539411180c60622086c121024900664428019144d040e1c791a481a705a40bb894a8183392c0968e4680bb401c1e0839927d60cc40a884928063234414c4023816a0174011805701820df40188117000500c624a837d0d3a20b412188d10062034c21191d103a1030605a802306fa028c36d80c100061a748ae938e818302d4011805d00ae1a3c0fb80c106fa20b42d280a30db64574947937f0bfe1a1425290d30a1503061be80a30db620b424990db0615008e02e80b500ae052400181ad0092040c011887d275e045a011c0b50092008c086837900c2193c0608110835b07e40a4c05d016a015c34e88d1235601240698761029218ac1bc83ef01823cf20a4c2910786008c086900707e603040308111820e0442069d15d0d39017602e805701a618ac08b84950005045e8288ef30d523c72069c0b500ba0f8c97b900700ae163c855908310f902b683e842280bb02d41f192f7200e015c1be8061015a0f0c140805d03fa169406981030c9e045c0e0805b104a07a4793411787860a041f180d3035a143c90a83410e1e01c2081c1e7016902b605a81e7015a0df403080b507c64bdc803864f03be015c011810d1b8a044408b912f02063852056c37d00c202d41f192f7200e04340ff80ad0c9e371408881171c463852056c1ad06fa018405a83e325ee401c02b8149029e07f42d280f111a20d048a28d39015a04420ffc0b507c6077c0f3d15d03f9077e1be80b525ee401c060c2f103d1015e02b81df002a043406081e70a720bac2e885730a9216520f3c3d103bf14ec0fe41af9bc203ec6f6417981f637aa080cd472109015e02b853b020102ee7f080ff1f6501561bd80608047077c0ff810d00aa115c0bc8023040a1c2a011c5a7039614ec98e817d263e40bc230838f07360e7c011837b015a05740e084f1134902b62c0849f250202ec2b44023a63a0e7c1cd931f02fa14ec2d38e071016071c01181e7015a40fc0d782e70411081602a84e3020105e608682f302f101560ef81ff021a33749b590950f3e081416f82eb16d62d7402a8b5a840b077c086909519ba1e7c9b581ff12020b7c1788b111642015458941df83fe077c00a82f305be14320efc1ff0409) (ReplayFast.packedGroup 6 0x10440024117a6060012088cce3000903e6919800481eb453400240eba22e0012074d15d000903362d28004818b16cc00240bf8a6e001205cc53d000902de29d8004816b160400240b38b4e0012052c5bf000902562dc8004810f16dc00240838b6a0012040c583000901ce00280732572020478487ef028203ec77d4081800a01cc95c80050fde050403fc12d012a3be2039d1b3000a4ae43f78141036d01460968f0a80873564000828c80330064074804302ee4fc44fd4043800a00640288079019a05dc0214051803203a4028825900022802028c07300a20ec403f82e9143901fe17480f9142d01ce2d18019004a00040688281080a0ec482c82ef142640fc52883531485014e18f92ac804308fc010404380c629b44fd8a73249a1f143e892a71495006632b8f251e72010c00c812300a6038406b900d13dd014e16e805182ee295a021c00500e21b6c8ae8177092629b4539866d1e69006601280d1003100be7d981631bf900a6011801d80a225ca005c16903a6002a00ac48504923aba002c029016a0054002812125c9005605a8121137d001600a8005005e164200ac0b5003a005408881210b460f840f087310e6a40543ed928b256e14aa017c005016a04842728615056213d200ac005016a048400a85a90d82010c01785c5208a1f143e892b709f9010e00280150d8202d409085a90bca1b6411a402f805e02d40908172805f00541f1868305b215c41bb8082802b02d409080292832001401480b5003a0054090808107c6010c2c9859121a216542e883bf023619bc1ec82f906b21f149518769255640443b1813904f215cc815862d219e14e40ba802f02c24c2c9cc4043808605dc2774043877600a405a801d000a0054021812100e61854361863d0afe41b4172866f0f8a1f2c3e6854720221d7437e809906fa09dc10185290b4201fc0ec8319062e02cc05f80b707120bec91580e103ca058402981bf264a37ea03fc0b5003a010c1be809904ee048431e866f002a001409c814302ea06fc31b853904024c3c6b98fea80e700a402180b5003a0be41ac807f0afe19bc062820300e602641be827680e70be41ac857f0cde031400a8005279a01ca03fc029016a020400a80430242029403f839325f2021a052c043016a007409082e50a6603ac986407f805202d400a8043024201fc043c533281a3904412407f8052005466f80b506b202041f1801d008602641be807f04663df46ea848102523e02040c029016a04840aa80b50242029400a818280ff010c05a801d0132213a021c0430c220352021c629008609b404340438c52010c04080870172045c00a837701d6001405a8121027a01fc81982250e62196439980f4827b005405a801d254a0092075c0b5024203aa08bc117027903ae2998005016a0484272837701d5045e08b818305a60ddc1be85d1044a1afa09ec0b50242155c1bb80a4822f02d4090875f05a619e2021c0b9016a0484021808701720d44002928b0f8a1f4408b850d25de180208bc0050e2e3042075c37d0b5e18f49b385a8817302e479980b502421b7205cc5ef016a048405c8c3d0c9218c497f8028817302d409092e50051021e0148083816a04849794081816a048436e8086805f02d400e81c3005e0702018c60f05a900a605c80810766001401482dd022e1a22014c08105d20bbc04180b5005202e4002801d006213d42a5859105964f8c302403181020ba41778029006202e405a801d01d614842c682cb03de3042075c3b3256e1f543ed8d710e6a02d40754083816a02e404080290062001400e86150a524adc17782e90a8e1654165830d0cb1020605c800527e21802014c0b900524ccc0414029805213f405c83b3000a020205cc0b50242007405c8405045618f2018c0050061047e8c280fd808208f2002c0b5000a0072041d3c1023d01be04a8f5080db41f47f44051801611fc1df92e70f8a1f440288a3512b90146028869b131626b2028c01d0f8e058466e8025135a03f40ac89d88017002c4ad85a300a21fd403689d70afe26ac3da87d50fb61c9c80a8735249a061c9578083277101b64d58051133606144dc801d0db6105c4e8800b12b6168c3498b170fae1f6c851873509e61a6c02490fb0049014602889b900da0ed44e8406d803a002c4ad805102da26e2028c00b12b60144012936713550146005895b00a21a6c70c89aa80a30074005895b0092275c9e689aa801726ac028899b001600941ab82f9030a26e409e801d212a44fc4eb4051830a26e400e89ab0782002c012909513ae15fc1df878d0f8e01b40b080fd13a201448ae869a80a31604271806f031619a4251814b2182437c26f400b803a06144dc909513ae15fc1df8cdd13561a6c0d4899b06f2002c028806f13a219a429e8d0c835300744d5818513720f6c66e869b212a4f9c4eb4185876226ac07c89ce82f3167c511416d82da46820acc5810a6e44e207ac3d91a3103b64d680ed1309038e4b38965279a25ca06ec06701b902060148529042613d2018c3e107aa1802017c099005d002e1e0801d21be002c040803105fa03d419840818b02133425e84cb26e500c601883c1224e0cc419b839905fe17f41fb86db0d0900c629e93a48017437c040800b0f12012c21285f30061002e19b88bb001502060718789010208c401840e3803a))) (q (q (ReplayFast.packedGroup 6 0x4bc6ff402f817e066a013c125024601ac2e14007816e001c02280b9023e00cc0268628800f00bc05c80070372024c023920120464ab40134047816e04f2003c0b7031602e407e92ad000d00c607e8422804f0cdc013402f817200bc0a081bd016e00c4314818a806302e40178141037a02dc1bd818b017200bc06a8043004d00be0de8127017200c41bc802f08d2009a017c03106fa06f409380cf01a20de410d80b70d3a00cc3148109005e47040a28544806306f409380b7008e465c0c58127232e0114314810100fa00c2023c1bd000d00c63758030806702dc0cd80fb1e1603ec05b819b03b6058c6dd4027804e00cc7f48125237204240198fe901fa02b2019c02701aa183c08f81a0804f009c01980c7239e3fa2019c6f7092a1f2406a8f3126423e443538ff6804f03647f480410159001e003812f1b81001e0038f0c8023011c38a91850066119a004c0071bee04bc7e4400780b207f4003811d022245cc00480111ee2093c8b98f711a6604a406f843309fe3aec798834500be1d1c3a590dd0e3a02a427180cd09ee02fc8cf846724023a3470e8f5b2312009c2f385c90416434c182815a815304a427f8f3122e63dc42198ebb00be1d3438480a91eee13347288e8d022633ca094c1571fb500468d6800980b23eba003c11d1a663bfc3ca80cd0022057c004800721a635bc2e4841d09a2061208ecd931af217cc16b411ba0421e0a088cddb1bee4d0c700401180221bb2054d0d5015210c206fc0b70172046c86a80a98b92075204ac0c5010901466fe81331f9900c60d78163025e3e8a006c0950252477400680511e2e00363e4800d012a23cc0aa812900621f0400080190dee0672018c1a7001a0254479813b0ab6020400080410062037c238811d1112003404a80d911e604ec2ac91b50dee037c2ad808108e2034467090250baa044408e81a7031a04a48c880a88223044494283f3219a4f12054c0950002006409480a90259037e04a800d01b223cc09d8559236a1bdc23481b7014902a606f80a8836f409436286290e7a23242c7418d801a02544798001008200c406c8079058e04740c641a78c16003404a80d911e604ec2ac9025236904ee006809502b223ca096c0df16cd04a604a800d019a03a40ac8b2481ff03fc0ab812d1bdd03fe6fa812f1f8d037e06f86d117b903860e684a308cd0256006812701c2025408787c9041a055c0968de881c302d40409208801b003407080ff034903860d280e11c96047409d80ed1fb503860db813f01c2066c06681a702b2010c78c40e1836e04a407041b781aa069c307860b1f8203ec7d440e181c204920d3c0e1024a03fe00080fe806301a447a400d8062003204ac095019a066a0d1c49f013103fe045801880b3183c06a401b803607dc07f8058810b03e40cd80a5010a3c54265812f1e7a372479584950dee49b4001419380f6064a0cbc4a30a85062e0cd8108827b066c09f40ed801603b409e8103027d04f60e9800a825310d409f410381fa3d32076c04301a9037e0a38478817b0dcc4de4073819a02d44624045a322011202cc1291be5006e7e081f7003637a201fc037084e02dc0408039093e23040d6813d0a2a00ea00ec1070cae00747c48e5306c203b44aa4039816e00e40b98098807302dc01c81bb006d00f6066817d01bd00ee06688290a0e036a01bc03701d200e65928081022d00de01b8039245202dc01d843510fa0d0c02a9320807702dc066849f033e06ac40f4039806e02dc0e84037806e003c310860f092a182c05b826d1f82000c3548ee8806f00dc08180b700ce01ac1aa81d0806f018402c80b700c2065c01e81c3006e14248d9887c806f00fc764803d1cd2033405b80730206062c01d81a3125e3be42f68edb1e12383412484b1006e25b43a080bd0f0200e20d1c061016e07ca0cbc0cd016e01cc04e418b819a02dc03980b5093e042e45f88c10139040e06680b700e6040c45f84748207036406680b700e63c2c07bc0411c7d038e996828a81b702040e7904e80b702dc362870f019a016a04cc0cd01aa1254485408d893e067a03fc0e312a101be06a8495111d016e05a82888043142414c400d80fe3bec07d8f088003076c0468073019a4354037809900c2023403980cd001a000483e921b0482094c0fd400d81320184010800d014a023432b805b0dbd022681182988043048c01080f7011a01cc06690d50cae076c037cfdd025a3f2a010c073011a02cc091810b012600840c5807903b10086039855901260234010845f0345008604680730ab206dc059812302160264030809300424eac73f894901ea00041e4821e804301cc06680db032e023403980cd21aa0264030862903ae022432781030c9a39040d3806f1fd200840f441d988be06360c680f483a7010c16a41039f4e03ec7df405ba2620904081400580b600120dfc6c9000906de0f3800481bb037400240c3818600120dac1b5000906b6a1280048353078c00241a3834600120cfc74f000900d601a800481cf039c002418d831a00120c5c19f00090226044800482bf057c0024185870e001203cc0790009060e84a800482eb1bfc00240498092001209dc13b000905ce14e800482db1fbc0024159a57200120aac2070009050e20a800481e303c4002413d8616001209ccf11000904863e380048237) (ReplayFast.packedGroup 6 0x1c03c851501fa1c5406d800908ce03840e58017021a0fb2004c0630e85001e314800708a21c52003c00d01aa025425e85150012132c05f8611092a036c00381bf0286030c1ca80110e863cc406b82dd0dd5001e00687c9017e1b7c00382048013122c0214007814a00040048149002a001c7da4015800e1f247dd400981a21404011400180020164795400182ca00240008007800e033407c81391649001e06880228003002400380010012005402080a10eca026c8958069003a09b40128021003647fc063879c8037002400a80010eca0104895809b00d2028400e826d004a00840d4801b0015009600480a1003a09b4020809b0eca46040d480290f3d00867e78ff31cae3de47b08e8f0f0618248d3401d8012010404d80690142000400e80f901b209c200ec01d0012010404d806922561d9400080151d4e05bc052916d0f3e034c0b58167004238947438e7b030201dc0794021832a3e147cb80211ed100760048041005601cc012871523fe00743cf402b810205d400dc01b0f3e34b4014c0d3003b051c7f1401b80120104895876501023a9c8d781a9010e1e7c059801d005500060048041240202d407c8001003600cc0508765099a1e7c13580288003000413380a08067006c00480a104d61cec0694029801244ac7538087018202cc00ec11502ee0114069401b800e002200ac041048a03dc0508061013a06440078069003618a4014801d002900ae72784e91c9100260048dff0056002406a8dfe8057182c7024009801200ac02c81fe805700ac00780330032034a019cea7005646bc23e400982c600ac0078fb5001200948ff81928013058c7da8033005600248ec8204801336640198515019a13dc1a78008805703fc0c4802b006e055c6ff403781fe06247f1802ba826033407c8087010243a2014c70b000a01c2011c0850159008608d9186803b4804122802b1e9d0056242801d002a09247b784e91ed900767ac8f5509d23aa200dc0a1008e00e2000c1b10001003e05c8021003618a4007801d016e01f200ec0310039006e00d80218366008a000c001084e00dc8ee40018046039c00084950041000600280010046039c03a870a804700040118007016e02e406280830a2a4774014813f0c52035404b80910baa467401d90a5223612a201dc001016e4774014813f0c5209943e482c71112015c0bb898c805302dc00080b901b2444474f91dd01b2001438580291a8e000a014c4ed1e15008e00080b31aca001422b8023016603ac03281ed1aca001400381050196100c32286de804702cc6b280eb03da03b422780050806115a003c007092a3caa003c02323ba00140268001800e0002011c0b70369007609880590411006e035805e800b0014003801a800b001400e4021a3ba004a00dc01b000a000400ec0230389006e014801d00360014010884f1e9e077a014c37900a9008600d8005001a4704028879e803b069400dc059000a003400d87c90046054c7e98e0302663f9200dc69d000b02dc002862900360014314837d016e026406a8611094e068c01c826f269e072200dcf57003500160248005003a00dc21380b7019a02d4015849f0e0a06b40d588bc803b00e4002c023003a0de41be80211e9e012405b8cdd019a05b40b9864f000a00ec4cf8028807702dc006402983e201fa010c0b70349007600e802b0051007600e80b7038e0724024864f02560574025802101dd007600e80b7038e0724095803f019a00ec0a7805c8077057402581a4805302dc0e481c7029a00fc0d280670076022200ec0b7038e072403380ef0a120a64190850502fe00fc02480cd016a054407c805b029e092c2c781cf01c615a442b80ab005204d41e1801d261e02c49bf401d81f202dc0e3817f0496072403380ef0a120a6401f80cd016a073c2828029001a016c071856910ae390c057804902a2163c66e919327324964027801c805302dc0e3817f0496033401f806701de141405a81cf0ad202bc05580f9001a142414c805b03920544024838f27260aa492c91070051019e05b81c90f1218aa02ad3ab003500fe2aa81168037401c1cc8379001a0f04015803f03ba006a01fc379001a401c1e6936b020e028c0f58657005600fc9c780551c8a39643558e4c80ab028c0f5809f26661b4a01fc379014607ac32b802b1fca3e4c3558fed09263fea00dc137005600e41bc8657007e071c0bf90db003500fe32b83791f121aa47ee402b8172019c02a80df007e4774015801280cf02e40b980e480ab054405c81c906f21b7c02a405d8076007a02acf2b005700ac1bd8628805700ac0a880b9204e024c13583370d02017407a402b82a202e405a819f09ba1564340808702020154015862904d6017436f402b82a202e405a819f0ab2021c26e86810dbe04040a880b900aa070c033802b011a4774006879f031e02e41f286a10151040605c8151011a07240e0837b0c5207e206fc0b5017203b49db815101ea05cc1bc9385033e010481340d1800e0032063c08102e902ee253819681531a440544073964a02fc03940ad8a860032054c0bb1f99014634e869100a23f82049c00d0392010481b407d80ae0712026c70b009a000a035c0b701be504c104405f9b7e04bc785404d85263a9a015c0b5029600aa023c49f017e02d4066810a808b059c4ae40339f9e)) (q (ReplayFast.packedGroup 4 0x600380031376167c4d383db0dae1f5c37d8001000a001c4a2808b00290016003800f038a05f401e806f1e49000600380031376167c4d383db0dae1f6c39a895705a2061c9dc870b128a058400780010dbe1ad400289bd00de05ea002c00d003e00d424a8f248007004c0088005002e00040f58019000603c40044019892a42247924017801a001c0b0916700321a4c00184950a0610e400b80dd021d0066003915f12a9005e24a88d10872108c09f4013800e00140908183038a03a40048003092a140c21c80128013001c0048693136a49f44a14015800e269c08c81708023001c0e2400d800e03343cf80cd033100260038693135d001e003800d0012023c8e690db1e49001e0038209001a47cc092400d803203540068043000e00b2006c0190f92001c00680fb1e01003600c800d024e01ec3e482ac801b003428a80cf0192020400c80d50f9203440048011002a023c00b919d017615a42318f2c8033001c09f40098c52002200ac0070261002600380d1027e009c8dc8f24800f002400380fd020601b42104009801a0054008851501fa159402980071fd20054006800920fa448200ac0070a2a00442458f2280130024003805e8023003406880cd012a02b2004c00d005e029c0184007823e003431480d1003246bc05f8095097a) (ReplayFast.packedGroup 1 0x2d2001c005800d02b2001c001800107d6002400280bd02f22762004c00700020fac007894b0b3e046451140058af60002001c0bf0021))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28527 : (runProg 6 (evenMask 217) (s28527,get4 s28527 0) p28527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h40 h56 h60 h63 h64 h78 h80 h88 h91 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u56 (R u40 (R u24 Z2850 24) 40) 56)
  have u54 := (R u56 (R u40 (R u24 Z2856 24) 40) 56)
  have u52 := (R u56 (R u40 (R u24 Z2859 24) 40) 56)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s28527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4032,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4935,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5564 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z6874 u54 54) u55 55),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z162,Z4350,Z162,Z162⟩,⟨(R u93 Z1070 93),Z5195,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z2035 40),Z5720,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2991,Z7248,Z2991,Z2991⟩⟩,⟨⟨Z343,(R Z4568 u100 100),Z343,Z343⟩,⟨(R u93 Z1299 93),Z5313,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2224,(R Z6156 u55 55),Z2224,Z2224⟩,⟨Z3341,(R (R (R Z7449 u16 16) u55 55) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z551,Z4807,Z551,Z551⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z5446 u91 91) u103 103),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 Z2356 109),(R Z6578 u52 52),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3639,(R Z7699 u52 52),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4094,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z933,Z4964,Z933,Z933⟩,⟨(R Z1761 u100 100),Z5603,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z7036 u64 64),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R Z192 u100 100),Z4404,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1141,Z5215,Z1141,Z1141⟩,⟨(R u109 Z2115 109),(R Z5768 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z7302 u16 16) u54 54) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4626 u103 103),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1343,Z5338,Z1343,Z1343⟩,⟨Z2249,(R Z6280 u55 55),Z2249,Z2249⟩,⟨Z3433,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z580,Z4832,Z580,Z580⟩,⟨(R u93 Z1493 93),(R Z5468 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2397 45),(R Z6712 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3741,Z7738,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4223 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z986 u91 91),Z4986,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u40 Z1823 40),Z5638,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2778,Z7092,Z2778,Z2778⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4482 u91 91) u103 103),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1194,Z5242,Z1194,Z1194⟩,⟨Z2166,Z5845,Z2166,Z2166⟩,⟨(R (R (R Z3182 u54 54) u61 61) u64 64),(R Z7397 u64 64),(R (R (R Z3182 u54 54) u61 61) u64 64),(R (R (R Z3182 u54 54) u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z476 14),Z4738,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1369,Z5366,Z1369,Z1369⟩,⟨(R Z2291 u124 124),Z6350,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3495,(R Z7495 u52 52),Z3495,Z3495⟩⟩,⟨⟨(R Z613 u80 80),Z4854,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1527 93),Z5501,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z6788 u16 16) u54 54) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3866,(R Z7778 u55 55),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4296,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1023,(R Z5015 u100 100),Z1023,Z1023⟩,⟨Z1957,(R (R Z5681 u91 91) u103 103),Z1957,Z1957⟩,⟨(R u113 Z2928 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z300,(R Z4523 u103 103),Z300,Z300⟩,⟨(R u24 Z1212 24),(R Z5270 u100 100),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2188,Z6038,Z2188,Z2188⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z7419 u16 16) u55 55) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z512,Z4779,Z512,Z512⟩,⟨(R u60 Z1422 60),(R Z5421 u100 100),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2322 109),(R Z6436 u55 55),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3570,(R (R Z7556 u52 52) u64 64),Z3570,Z3570⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4884,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5536,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2518 113),Z6846,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3982,(R Z7821 u52 52),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4061,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z906,Z4941,Z906,Z906⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5572,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z166,Z4370,Z166,Z166⟩,⟨(R u93 Z1083 93),Z5199,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u56 (R u40 Z2040 40) 56),(R Z5730 u103 103),(R u56 (R u40 Z2040 40) 56),(R u56 (R u40 Z2040 40) 56)⟩,⟨(R Z2995 u124 124),(R Z7272 u52 52),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4583 u100 100),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1321,(R Z5319 u103 103),Z1321,Z1321⟩,⟨Z2235,Z6198,Z2235,Z2235⟩,⟨Z3357,(R (R Z7454 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z561 u91 91),(R Z4816 u100 100),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1473 29),(R Z5452 u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2361 109),Z6590,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3645,(R (R Z7719 u52 52) u55 55),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4115,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z953,(R Z4969 u100 100),Z953,Z953⟩,⟨Z1770,(R Z5611 u100 100),Z1770,Z1770⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z7068 u16 16) u80 80),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4436,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1145 u88 88),Z5224,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2133,(R Z5777 u100 100),Z2133,Z2133⟩,⟨(R u60 Z3062 60),(R Z7314 u52 52),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4642 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,Z5343,Z1347,Z1347⟩,⟨Z2253,(R (R Z6314 u16 16) u80 80),Z2253,Z2253⟩,⟨Z3454,(R (R (R Z7477 u16 16) u52 52) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4839 u91 91) u100 100),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1497 93),Z5475,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R Z6758 u52 52),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3760,(R Z7750 u55 55),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4236,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z991,(R Z4993 u91 91),Z991,Z991⟩,⟨(R u40 Z1831 40),(R Z5656 u91 91),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2782 u120 120),(R Z7144 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z277,(R Z4490 u91 91),Z277,Z277⟩,⟨(R Z1198 u88 88),(R Z5249 u91 91),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2175,Z5974,Z2175,Z2175⟩,⟨Z3205,(R (R Z7402 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z489,Z4742,Z489,Z489⟩,⟨Z1382,(R Z5375 u100 100),Z1382,Z1382⟩,⟨(R u45 Z2297 45),Z6368,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3501,(R Z7516 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R Z617 u80 80),(R Z4862 u100 100),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1533 93),Z5516,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3875,(R (R Z7782 u52 52) u54 54),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4317,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1030,Z5024,Z1030,Z1030⟩,⟨Z1969,(R Z5688 u91 91),Z1969,Z1969⟩,⟨Z2946,(R (R Z7193 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z314,Z4536,Z314,Z314⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5277 u103 103),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2198,Z6058,Z2198,Z2198⟩,⟨Z3317,(R (R Z7435 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z520,Z4788,Z520,Z520⟩,⟨(R u60 Z1426 60),Z5426,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2328 109),Z6498,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3589,(R Z7587 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R Z771 u80 80),Z4896,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5543 u100 100) u103 103),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2530 49),(R Z6852 u55 55),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3998,(R (R (R Z7833 u52 52) u54 54) u55 55),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4074 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z921,Z4947,Z921,Z921⟩,⟨Z1734,(R (R Z5588 u91 91) u100 100),Z1734,Z1734⟩,⟨(R u113 Z2605 113),(R (R (R Z6941 u16 16) u54 54) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z175,(R Z4382 u100 100),Z175,Z175⟩,⟨(R u24 Z1096 24),Z5203,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u56 (R u40 Z2046 40) 56),Z5741,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7283 u54 54) u55 55),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4592 u103 103),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1328,Z5327,Z1328,Z1328⟩,⟨Z2239,(R (R Z6234 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3375,(R (R Z7458 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z565,Z4821,Z565,Z565⟩,⟨(R u93 Z1485 93),Z5457,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R Z6640 u55 55),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3710,(R (R Z7723 u54 54) u55 55),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4202,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,Z4974,Z960,Z960⟩,⟨(R (R Z1812 u100 100) u103 103),Z5620,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2714 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,Z4452,Z244,Z244⟩,⟨(R u24 Z1149 24),Z5229,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2151,(R Z5791 u103 103),Z2151,Z2151⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),Z7330,(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4666,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,Z5350,Z1354,Z1354⟩,⟨(R u60 Z2259 60),(R (R (R Z6328 u16 16) u52 52) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3462,(R (R (R Z7481 u16 16) u54 54) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z599,(R Z4843 u91 91),Z599,Z599⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5482 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6770,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3773,(R (R Z7755 u52 52) u55 55),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4258,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z997,(R Z5000 u91 91),Z997,Z997⟩,⟨(R u45 Z1873 45),(R (R Z5663 u91 91) u100 100),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7158 u52 52) u54 54),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z289,(R Z4494 u91 91),Z289,Z289⟩,⟨(R u24 Z1204 24),(R Z5256 u91 91),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2179,(R Z6006 u52 52),Z2179,Z2179⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R (R Z7407 u16 16) u55 55) u80 80),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z501,Z4768,Z501,Z501⟩,⟨Z1413,(R Z5392 u103 103),Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z6406,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3540,(R Z7525 u52 52),Z3540,Z3540⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4869,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5524 u91 91) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z6815,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3880,(R Z7788 u54 54),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4325,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1037 u88 88),(R Z5031 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1974 u104 104),(R Z5700 u91 91),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u60 Z2961 60),(R (R (R Z7198 u16 16) u55 55) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z323,(R Z4556 u100 100),Z323,Z323⟩,⟨(R u56 (R u24 Z1220 24) 56),(R Z5286 u103 103),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2211,(R Z6086 u55 55),Z2211,Z2211⟩,⟨Z3323,(R (R (R Z7440 u16 16) u55 55) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z529,Z4794,Z529,Z529⟩,⟨(R u60 Z1431 60),Z5434,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2332 45),(R Z6532 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3614,(R (R Z7618 u52 52) u54 54),Z3614,Z3614⟩⟩,⟨⟨Z776,Z4924,Z776,Z776⟩,⟨Z1645,(R Z5549 u100 100),Z1645,Z1645⟩,⟨(R u113 Z2550 113),(R Z6863 u52 52),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z4011 u100 100),(R Z7840 u52 52),(R Z4011 u100 100),(R Z4011 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4083 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z929,Z4955,Z929,Z929⟩,⟨Z1755,(R Z5593 u91 91),Z1755,Z1755⟩,⟨(R u113 Z2615 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z184,(R Z4391 u103 103),Z184,Z184⟩,⟨Z1131,(R Z5210 u91 91),Z1131,Z1131⟩,⟨(R u56 (R u40 Z2050 40) 56),(R Z5759 u100 100),(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7296 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u40 (R u24 Z369 24) 40),Z4615,(R u40 (R u24 Z369 24) 40),(R u40 (R u24 Z369 24) 40)⟩,⟨Z1333,Z5331,Z1333,Z1333⟩,⟨Z2243,Z6250,Z2243,Z2243⟩,⟨Z3417,(R (R (R Z7469 u16 16) u54 54) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z573,(R Z4828 u100 100),Z573,Z573⟩,⟨(R u93 Z1489 93),(R Z5464 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2393 45),(R (R Z6670 u52 52) u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3733,(R Z7732 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4215 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z981,(R Z4981 u100 100),Z981,Z981⟩,⟨(R Z1817 u103 103),(R Z5627 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2768,Z7086,Z2768,Z2768⟩⟩,⟨⟨(R u14 Z258 14),(R (R Z4473 u91 91) u100 100),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1186,(R Z5237 u100 100),Z1186,Z1186⟩,⟨Z2158,(R Z5817 u103 103),Z2158,Z2158⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7377 u52 52),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z459,Z4704,Z459,Z459⟩,⟨Z1358,(R Z5357 u91 91),Z1358,Z1358⟩,⟨Z2272,(R (R Z6338 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3488,(R (R (R (R Z7485 u16 16) u55 55) u64 64) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z606,Z4850,Z606,Z606⟩,⟨(R u29 Z1507 29),Z5489,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6783 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3858,(R Z7764 u55 55),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4278,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1006 24),Z5007,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1920 u103 103),(R (R Z5667 u91 91) u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7167 u55 55),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z296,Z4518,Z296,Z296⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5262,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2184,Z6024,Z2184,Z2184⟩,⟨(R u63 (R (R Z3237 u55 55) u61 61) 63),(R (R Z7412 u16 16) u80 80),(R u63 (R (R Z3237 u55 55) u61 61) 63),(R u63 (R (R Z3237 u55 55) u61 61) 63)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4774 u100 100),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1417 60),Z5410,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2318 109),Z6416,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3563,(R Z7546 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4876 u103 103),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1565 29),(R Z5530 u91 91),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),(R Z6842 u52 52),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3884,(R Z7796 u64 64),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z139,(R Z4338 u103 103),Z139,Z139⟩,⟨Z1042,Z5042,Z1042,Z1042⟩,⟨(R u40 Z1984 40),(R Z5711 u100 100),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2979,(R Z7210 u54 54),Z2979,Z2979⟩⟩,⟨⟨Z331,(R (R Z4560 u100 100) u103 103),Z331,Z331⟩,⟨(R u29 Z1255 29),Z5296,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2219,Z6126,Z2219,Z2219⟩,⟨Z3331,(R (R Z7444 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z542,(R Z4803 u100 100),Z542,Z542⟩,⟨Z1451,Z5438,Z1451,Z1451⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6552 u54 54),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3620,(R (R Z7622 u52 52) u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4928,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5554,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R (R Z6870 u52 52) u55 55),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z4019 u103 103),(R (R (R Z7845 u54 54) u55 55) u64 64),(R Z4019 u103 103),(R Z4019 u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4042,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z883,Z4938,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5566,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,(R Z6879 u55 55),Z2575,Z2575⟩⟩,⟨⟨Z163,Z4351,Z163,Z163⟩,⟨(R u93 Z1076 93),(R Z5196 u91 91),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z5725 u103 103),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z2992,(R Z7251 u52 52),Z2992,Z2992⟩⟩,⟨⟨(R Z348 u103 103),(R Z4571 u100 100),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1304 u91 91),(R Z5315 u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2225,(R (R Z6174 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3351,(R (R Z7450 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z556,Z4808,Z556,Z556⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5447 u91 91),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 Z2357 109),(R Z6580 u52 52),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3641,Z7703,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4095,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,Z4966,Z934,Z934⟩,⟨(R Z1762 u100 100),(R Z5608 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7039,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z193 u100 100),Z4414,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R Z1142 u88 88),Z5216,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2116 109),(R Z5769 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R (R Z7303 u16 16) u55 55) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4627 u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1344,(R Z5340 u91 91),Z1344,Z1344⟩,⟨(R u60 Z2250 60),Z6288,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3434,(R (R (R (R Z7474 u16 16) u52 52) u54 54) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z581,Z4833,Z581,Z581⟩,⟨(R u93 Z1494 93),(R Z5471 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6749 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3756,Z7739,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4226,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z988 u91 91),Z4989,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u40 Z1825 40),Z5645,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2779,(R Z7122 u52 52),Z2779,Z2779⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4483 u91 91) u103 103),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1195 u88 88),Z5245,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2170,Z5855,Z2170,Z2170⟩,⟨(R (R Z3183 u54 54) u61 61),(R (R Z7398 u16 16) u80 80),(R (R Z3183 u54 54) u61 61),(R (R Z3183 u54 54) u61 61)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4739 u91 91),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1370,Z5368,Z1370,Z1370⟩,⟨(R (R Z2292 u100 100) u124 124),Z6358,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3496,Z7498,Z3496,Z3496⟩⟩,⟨⟨(R Z614 u80 80),(R Z4859 u100 100),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5511 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z6789 u16 16) u55 55) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3868,Z7779,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4306,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1024,(R Z5016 u100 100),Z1024,Z1024⟩,⟨Z1960,(R (R Z5682 u91 91) u103 103),Z1960,Z1960⟩,⟨(R u113 Z2934 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z308,Z4529,Z308,Z308⟩,⟨(R u24 Z1213 24),(R Z5271 u100 100),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2189,(R (R Z6042 u16 16) u80 80),Z2189,Z2189⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7421 u16 16) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z515,Z4782,Z515,Z515⟩,⟨(R u60 Z1423 60),(R Z5423 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2323 109),Z6442,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3572,(R Z7566 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4887,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),Z5537,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),(R Z6847 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3986,(R (R Z7822 u52 52) u64 64),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4062,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,(R Z4942 u100 100),Z907,Z907⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5575,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z167,(R Z4374 u91 91),Z167,Z167⟩,⟨(R u93 Z1088 93),(R Z5200 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u40 Z2041 40),Z5732,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R Z2996 u124 124),(R Z7274 u55 55),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4584 u100 100),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1322,Z5321,Z1322,Z1322⟩,⟨Z2236,(R Z6210 u52 52),Z2236,Z2236⟩,⟨Z3359,(R (R (R Z7455 u16 16) u52 52) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z562 u91 91),Z4817,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1477 29),(R Z5454 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),Z6596,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3649,(R Z7720 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4190,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z954,Z4970,Z954,Z954⟩,⟨Z1773,(R Z5612 u100 100),Z1773,Z1773⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z7077 u16 16) u54 54) u80 80),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4442,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1146,(R Z5225 u100 100),Z1146,Z1146⟩,⟨Z2136,(R Z5781 u100 100),Z2136,Z2136⟩,⟨(R u60 Z3068 60),Z7318,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4643 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,(R Z5344 u103 103),Z1348,Z1348⟩,⟨(R u60 Z2254 60),(R (R Z6322 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3456,(R (R (R (R Z7478 u16 16) u52 52) u64 64) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z593,(R Z4840 u91 91),Z593,Z593⟩,⟨(R u93 Z1499 93),Z5476,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6760 u55 55),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3762,Z7751,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4246,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z992,(R (R Z4994 u91 91) u103 103),Z992,Z992⟩,⟨Z1833,(R Z5657 u91 91),Z1833,Z1833⟩,⟨(R Z2783 u120 120),(R Z7152 u52 52),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z283,(R Z4491 u91 91),Z283,Z283⟩,⟨(R Z1199 u88 88),(R (R Z5250 u91 91) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2176,Z5978,Z2176,Z2176⟩,⟨Z3207,(R (R Z7404 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z495,(R Z4743 u103 103),Z495,Z495⟩,⟨Z1383,(R Z5376 u100 100),Z1383,Z1383⟩,⟨(R u45 Z2298 45),(R Z6378 u52 52),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3503,Z7520,Z3503,Z3503⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4863 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5521 u91 91),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),Z6803,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3876,(R (R Z7783 u52 52) u55 55),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4318,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1031,Z5027,Z1031,Z1031⟩,⟨(R Z1971 u104 104),(R Z5691 u91 91),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u60 Z2950 60),(R (R Z7195 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z315,Z4546,Z315,Z315⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5279,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2199,Z6062,Z2199,Z2199⟩,⟨Z3319,(R (R Z7437 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z522,Z4790,Z522,Z522⟩,⟨Z1427,Z5429,Z1427,Z1427⟩,⟨Z2329,(R Z6518 u55 55),Z2329,Z2329⟩,⟨Z3591,(R Z7591 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R Z772 u80 80),Z4921,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1606,(R Z5544 u100 100),Z1606,Z1606⟩,⟨(R u49 Z2531 49),Z6853,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z4002 u91 91),(R (R Z7834 u52 52) u54 54),(R Z4002 u91 91),(R Z4002 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4078,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,Z4950,Z922,Z922⟩,⟨Z1735,(R (R Z5590 u91 91) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2612 113),(R (R (R Z6942 u16 16) u55 55) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z178,(R Z4384 u100 100),Z178,Z178⟩,⟨(R u24 Z1098 24),Z5206,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z5745,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7284 u54 54),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u40 Z360 40),Z4595,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1329,(R Z5328 u91 91),Z1329,Z1329⟩,⟨Z2240,Z6238,Z2240,Z2240⟩,⟨Z3382,(R (R Z7459 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z567,Z4824,Z567,Z567⟩,⟨(R u93 Z1486 93),Z5458,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2384 45),(R (R Z6656 u52 52) u54 54),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3718,(R Z7728 u55 55),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4206 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z968,Z4977,Z968,Z968⟩,⟨(R (R Z1813 u100 100) u103 103),Z5623,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2719 113),Z7082,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,Z4462,Z247,Z247⟩,⟨(R u24 Z1154 24),Z5230,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2152,(R Z5794 u103 103),Z2152,Z2152⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7347 u52 52),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4667,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R Z5352 u91 91),Z1355,Z1355⟩,⟨(R u60 Z2261 60),(R (R (R Z6330 u16 16) u54 54) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3463,(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z600,(R Z4844 u91 91),Z600,Z600⟩,⟨(R u29 Z1504 29),(R Z5483 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2467,(R (R Z6779 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3823,(R Z7757 u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4262,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1000 24),(R Z5002 u100 100),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u109 Z1905 109),(R (R (R Z5664 u91 91) u100 100) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7159 u52 52) u55 55),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z292,(R Z4496 u91 91),Z292,Z292⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5258 u100 100),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2180,(R Z6008 u52 52),Z2180,Z2180⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R Z7408 u16 16) u80 80),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z505,Z4771,Z505,Z505⟩,⟨Z1414,Z5397,Z1414,Z1414⟩,⟨(R u109 Z2315 109),Z6410,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3545,Z7532,Z3545,Z3545⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4870,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1556 29),(R Z5525 u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),(R Z6817 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3881,(R Z7792 u55 55),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4326,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1038 u88 88),(R Z5034 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1975,(R Z5708 u100 100),Z1975,Z1975⟩,⟨(R u60 Z2962 60),(R (R Z7199 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z325,(R (R Z4557 u100 100) u103 103),Z325,Z325⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z5287 u103 103),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2212,Z6102,Z2212,Z2212⟩,⟨Z3325,(R (R Z7441 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z531,Z4797,Z531,Z531⟩,⟨(R u60 Z1432 60),(R Z5435 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6534,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3615,(R (R Z7619 u52 52) u55 55),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4925 u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5551 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R Z6865 u55 55),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z4012 u100 100),(R (R Z7841 u52 52) u64 64),(R Z4012 u100 100),(R Z4012 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4084 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z930,Z4957,Z930,Z930⟩,⟨Z1756,(R Z5596 u91 91),Z1756,Z1756⟩,⟨(R u113 Z2616 113),Z7007,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z189 u100 100),Z4394,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1138,(R Z5212 u100 100),Z1138,Z1138⟩,⟨Z2083,(R (R Z5762 u100 100) u103 103),Z2083,Z2083⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z7298 u16 16) u80 80),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u40 (R u24 Z372 24) 40),(R Z4622 u103 103),(R u40 (R u24 Z372 24) 40),(R u40 (R u24 Z372 24) 40)⟩,⟨Z1335,(R Z5332 u103 103),Z1335,Z1335⟩,⟨(R u60 Z2245 60),Z6252,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3424,(R (R (R Z7470 u16 16) u55 55) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z574,Z4829,Z574,Z574⟩,⟨(R u93 Z1490 93),(R (R Z5465 u100 100) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6676 u54 54) u55 55),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3735,(R Z7735 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4216 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z983 u91 91),Z4982,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u40 Z1819 40),(R Z5630 u103 103),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2769,Z7088,Z2769,Z2769⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4475 u91 91) u100 100),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1190,(R Z5239 u103 103),Z1190,Z1190⟩,⟨Z2159,(R Z5823 u103 103),Z2159,Z2159⟩,⟨Z3158,(R (R Z7383 u52 52) u54 54),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z466 14),Z4735,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1359,(R Z5358 u91 91),Z1359,Z1359⟩,⟨Z2275,(R (R Z6344 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3489,(R (R Z7486 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z607,(R Z4851 u103 103),Z607,Z607⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5492,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R Z2484 u80 80),(R (R Z6784 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3860,(R (R Z7765 u55 55) u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4280,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1017,Z5010,Z1017,Z1017⟩,⟨Z1924,(R (R Z5670 u91 91) u100 100),Z1924,Z1924⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7168 u55 55),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z297 u78 78),Z4519,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u24 Z1209 24),Z5263,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2185,(R Z6028 u64 64),Z2185,Z2185⟩,⟨Z3306,(R (R Z7414 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨Z509,Z4775,Z509,Z509⟩,⟨Z1418,Z5418,Z1418,Z1418⟩,⟨(R u109 Z2319 109),Z6422,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3564,(R (R Z7552 u52 52) u54 54),Z3564,Z3564⟩⟩,⟨⟨Z724,(R Z4877 u103 103),Z724,Z724⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5532 u100 100),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2515 113),(R Z6843 u54 54),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3885,(R (R Z7818 u52 52) u54 54),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z141,Z4342,Z141,Z141⟩,⟨(R u29 Z1044 29),Z5045,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z2031 40),(R Z5712 u100 100),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2982,(R Z7226 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z332,(R Z4563 u100 100),Z332,Z332⟩,⟨(R u29 Z1260 29),Z5298,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2221,Z6130,Z2221,Z2221⟩,⟨Z3333,(R (R Z7446 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z543,Z4804,Z543,Z543⟩,⟨Z1453,(R Z5443 u91 91),Z1453,Z1453⟩,⟨(R u45 Z2337 45),(R Z6554 u55 55),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3632,(R Z7628 u55 55),Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4929 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5559 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R Z6871 u52 52),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z4020 u103 103),(R Z7849 u55 55),(R Z4020 u103 103),(R Z4020 u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4054,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z894,Z4939,Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5567,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z6880 u55 55) u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z164,Z4352,Z164,Z164⟩,⟨(R u93 Z1077 93),Z5197,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5726 u103 103),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R Z2993 u124 124),(R Z7259 u52 52),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4572 u100 100),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1307,Z5316,Z1307,Z1307⟩,⟨Z2230,Z6182,Z2230,Z2230⟩,⟨Z3352,(R (R Z7451 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z559 u91 91),(R Z4814 u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5448 u91 91),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u109 Z2358 109),(R Z6586 u55 55),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3642,(R Z7704 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z4104,Z35,Z35⟩,⟨Z936,(R Z4967 u91 91),Z936,Z936⟩,⟨Z1763,(R (R Z5609 u100 100) u103 103),Z1763,Z1763⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z7052 u64 64),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4422 u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1143 u88 88),Z5217,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5772 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3055 60),(R (R Z7305 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4631 u103 103),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1345,Z5341,Z1345,Z1345⟩,⟨Z2251,(R (R Z6294 u16 16) u80 80),Z2251,Z2251⟩,⟨Z3451,(R (R (R (R Z7475 u16 16) u52 52) u55 55) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z585,Z4836,Z585,Z585⟩,⟨(R u93 Z1495 93),(R Z5473 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z6754,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3758,(R Z7740 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4227,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,(R Z4991 u91 91),Z989,Z989⟩,⟨Z1827,(R (R Z5653 u91 91) u100 100),Z1827,Z1827⟩,⟨Z2780,(R Z7124 u55 55),Z2780,Z2780⟩⟩,⟨⟨Z270,(R Z4486 u91 91),Z270,Z270⟩,⟨(R Z1196 u88 88),(R Z5247 u91 91),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2171,Z5954,Z2171,Z2171⟩,⟨Z3195,(R (R Z7400 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z483,Z4740,Z483,Z483⟩,⟨Z1380,(R Z5373 u100 100),Z1380,Z1380⟩,⟨(R (R Z2293 u100 100) u124 124),Z6362,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3498,Z7499,Z3498,Z3498⟩⟩,⟨⟨Z615,(R (R Z4860 u100 100) u103 103),Z615,Z615⟩,⟨(R u93 Z1530 93),(R Z5513 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2494 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3873,Z7780,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4313,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,(R Z5019 u100 100),Z1025,Z1025⟩,⟨Z1967,(R (R Z5685 u91 91) u103 103),Z1967,Z1967⟩,⟨(R u113 Z2939 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z309,Z4531,Z309,Z309⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z5272 u100 100),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2191,Z6046,Z2191,Z2191⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z518,Z4786,Z518,Z518⟩,⟨Z1424,Z5424,Z1424,Z1424⟩,⟨(R u109 Z2324 109),Z6444,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3574,(R Z7582 u52 52),Z3574,Z3574⟩⟩,⟨⟨(R Z750 u13 13),Z4889,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1582 93),Z5540,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),(R Z6850 u52 52),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3990,(R Z7828 u55 55),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4066,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,Z4943,Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5579,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z172,Z4378,Z172,Z172⟩,⟨Z1091,Z5201,Z1091,Z1091⟩,⟨(R u56 (R u40 Z2042 40) 56),Z5733,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R Z2998 u124 124),(R (R Z7278 u52 52) u54 54),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z353,(R Z4590 u103 103),Z353,Z353⟩,⟨Z1323,Z5322,Z1323,Z1323⟩,⟨Z2237,(R Z6218 u55 55),Z2237,Z2237⟩,⟨Z3372,(R (R (R Z7456 u16 16) u54 54) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z563 u91 91),(R Z4818 u103 103),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5455,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R Z2381 u78 78),(R Z6600 u64 64),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3651,(R Z7721 u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4194,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z957,(R Z4971 u103 103),Z957,Z957⟩,⟨Z1788,(R Z5615 u100 100),Z1788,Z1788⟩,⟨(R u113 Z2708 113),(R (R (R Z7078 u16 16) u55 55) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4449,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),Z5226,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2144,(R Z5789 u103 103),Z2144,Z2144⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),Z7323,(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4644 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,Z5345,Z1349,Z1349⟩,⟨(R u60 Z2256 60),(R (R Z6324 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3458,(R (R (R (R Z7479 u16 16) u54 54) u55 55) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z594,(R (R Z4841 u91 91) u103 103),Z594,Z594⟩,⟨Z1500,Z5479,Z1500,Z1500⟩,⟨Z2435,(R (R Z6764 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3763,(R Z7753 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4247,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z994 24),(R Z4996 u91 91),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u40 Z1836 40),(R Z5658 u91 91),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2784 u120 120),(R Z7154 u55 55),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z285,(R Z4492 u91 91),Z285,Z285⟩,⟨(R u24 Z1202 24),(R Z5251 u91 91),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2177,Z5980,Z2177,Z2177⟩,⟨Z3208,(R (R (R Z7405 u16 16) u52 52) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z499,Z4746,Z499,Z499⟩,⟨Z1384,(R Z5380 u100 100),Z1384,Z1384⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6386 u55 55),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3505,Z7522,Z3505,Z3505⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4866 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R (R Z5522 u91 91) u100 100),Z1553,Z1553⟩,⟨(R u113 Z2508 113),(R Z6805 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3878,(R Z7785 u52 52),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4321 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1035,(R Z5029 u103 103),Z1035,Z1035⟩,⟨(R Z1972 u104 104),(R Z5693 u91 91),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u60 Z2958 60),(R (R (R Z7196 u16 16) u52 52) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z320,(R Z4553 u100 100),Z320,Z320⟩,⟨(R u24 Z1218 24),Z5280,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2209,Z6066,Z2209,Z2209⟩,⟨Z3320,(R (R (R Z7438 u16 16) u52 52) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z524,Z4792,Z524,Z524⟩,⟨(R u60 Z1428 60),(R Z5431 u91 91),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2330 45),(R Z6520 u55 55),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3596,(R Z7599 u52 52),Z3596,Z3596⟩⟩,⟨⟨(R Z773 u80 80),Z4922,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5545 u100 100),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),Z6854,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z4006,(R (R Z7838 u52 52) u55 55),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4079,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z923,Z4952,Z923,Z923⟩,⟨Z1736,(R Z5591 u91 91),Z1736,Z1736⟩,⟨(R u113 Z2613 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z179,Z4386,Z179,Z179⟩,⟨(R u24 Z1107 24),Z5208,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u40 Z2048 40),(R (R Z5753 u100 100) u103 103),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u60 Z3009 60),(R (R Z7286 u54 54) u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u40 (R u24 Z363 24) 40),Z4602,(R u40 (R u24 Z363 24) 40),(R u40 (R u24 Z363 24) 40)⟩,⟨Z1330,Z5329,Z1330,Z1330⟩,⟨Z2241,Z6242,Z2241,Z2241⟩,⟨Z3385,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z568,(R Z4826 u91 91),Z568,Z568⟩,⟨(R u93 Z1487 93),Z5459,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6658 u52 52) u55 55),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3719,Z7730,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4210,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R Z4979 u91 91),Z969,Z969⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5625 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2726 113),Z7084,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u14 Z249 14),(R Z4469 u91 91),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1160,Z5233,Z1160,Z1160⟩,⟨Z2156,Z5802,Z2156,Z2156⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7356 u52 52),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u65 Z452 65),Z4676,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,(R (R Z5353 u91 91) u100 100),Z1356,Z1356⟩,⟨(R u60 Z2262 60),(R (R (R Z6334 u16 16) u55 55) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3465,(R (R (R Z7483 u16 16) u55 55) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z601,(R Z4847 u91 91),Z601,Z601⟩,⟨(R u29 Z1505 29),(R Z5486 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2473,(R (R Z6780 u16 16) u80 80),Z2473,Z2473⟩,⟨Z3830,(R (R Z7758 u52 52) u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4266 u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1001 24),Z5003,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z1906 109),(R (R Z5665 u91 91) u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7161 u52 52),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4506 u91 91),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u24 Z1206 24),(R Z5260 u103 103),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2182,(R Z6014 u55 55),Z2182,Z2182⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7409 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4772 u91 91),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1415,Z5401,Z1415,Z1415⟩,⟨(R u109 Z2316 109),Z6412,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3546,(R Z7533 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4871,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5526 u91 91),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2512 113),(R Z6833 u52 52),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3882,(R (R Z7793 u55 55) u64 64),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4330 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1040 u88 88),Z5036,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1976 u104 104),(R (R Z5709 u100 100) u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2965,(R (R Z7200 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z328,(R (R Z4558 u100 100) u103 103),Z328,Z328⟩,⟨(R u24 Z1222 24),(R Z5290 u103 103),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2214,(R (R Z6110 u16 16) u80 80),Z2214,Z2214⟩,⟨Z3327,(R (R Z7442 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z536,Z4799,Z536,Z536⟩,⟨(R u60 Z1433 60),Z5436,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2334 45),(R Z6546 u52 52),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3618,(R Z7620 u52 52),Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4926,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u88 88),Z5552,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2552 113),(R Z6868 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z4013,(R (R Z7842 u52 52) u64 64),Z4013,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4087,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z931,(R Z4958 u103 103),Z931,Z931⟩,⟨(R Z1759 u100 100),(R Z5598 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2617 113),(R (R Z7022 u52 52) u54 54),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z190 u100 100),Z4401,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1139,Z5213,Z1139,Z1139⟩,⟨(R u45 Z2084 45),(R (R Z5763 u100 100) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z7300 u16 16) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z380,(R Z4623 u103 103),Z380,Z380⟩,⟨Z1336,Z5334,Z1336,Z1336⟩,⟨Z2246,Z6258,Z2246,Z2246⟩,⟨Z3427,(R (R Z7471 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z575,(R Z4830 u103 103),Z575,Z575⟩,⟨(R u93 Z1491 93),(R Z5466 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),(R Z6690 u55 55),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3737,(R Z7736 u54 54),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4218,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z984 u91 91),(R Z4983 u103 103),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1820,Z5633,Z1820,Z1820⟩,⟨Z2770,(R Z7089 u52 52),Z2770,Z2770⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4476 u91 91) u100 100),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1191,Z5240,Z1191,Z1191⟩,⟨Z2164,(R Z5826 u103 103),Z2164,Z2164⟩,⟨(R (R (R Z3179 u54 54) u61 61) u64 64),(R Z7386 u52 52),(R (R (R Z3179 u54 54) u61 61) u64 64),(R (R (R Z3179 u54 54) u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z471 14),Z4736,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1363,(R Z5361 u91 91),Z1363,Z1363⟩,⟨Z2281,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2281,Z2281⟩,⟨Z3491,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z611,Z4852,Z611,Z611⟩,⟨(R u29 Z1509 29),Z5494,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6786 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3861,Z7766,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4283 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1018,(R (R Z5013 u100 100) u103 103),Z1018,Z1018⟩,⟨(R u40 Z1937 40),(R Z5674 u91 91),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2921 113),(R Z7172 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4521 u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5268 u100 100),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2186,Z6030,Z2186,Z2186⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z7417 u16 16) u52 52) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4776 u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1419,(R Z5419 u91 91),Z1419,Z1419⟩,⟨(R u109 Z2320 109),(R Z6426 u52 52),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3566,(R Z7554 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4878 u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),(R Z5534 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),(R Z6844 u55 55),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3886,(R (R Z7819 u52 52) u55 55),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z158,Z4343,Z158,Z158⟩,⟨(R u29 Z1056 29),Z5049,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u40 Z2032 40),(R Z5715 u100 100),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2989,(R Z7243 u54 54),Z2989,Z2989⟩⟩,⟨⟨Z334,(R Z4564 u100 100),Z334,Z334⟩,⟨(R u93 Z1286 93),Z5301,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2222,(R Z6146 u52 52),Z2222,Z2222⟩,⟨Z3337,(R (R (R Z7447 u16 16) u52 52) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z545,(R Z4805 u103 103),Z545,Z545⟩,⟨Z1456,(R (R Z5444 u91 91) u100 100),Z1456,Z1456⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6564,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3633,(R Z7691 u52 52),Z3633,Z3633⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4931,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5560 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R Z6872 u52 52),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z4029,(R (R Z7851 u55 55) u64 64),Z4029,Z4029⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4058,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z904,(R Z4940 u91 91),Z904,Z904⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5570,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),(R Z6883 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z165,Z4362,Z165,Z165⟩,⟨(R u93 Z1082 93),(R Z5198 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z2039 40),(R Z5727 u103 103),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2994 u124 124),(R Z7264 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4582 u100 100),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1311,Z5318,Z1311,Z1311⟩,⟨Z2231,Z6190,Z2231,Z2231⟩,⟨Z3353,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z560,Z4815,Z560,Z560⟩,⟨(R u29 Z1469 29),(R Z5449 u91 91),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2360 109),(R Z6588 u55 55),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3644,(R Z7712 u52 52),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4114,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,Z4968,Z941,Z941⟩,⟨Z1765,(R Z5610 u100 100),Z1765,Z1765⟩,⟨(R (R Z2678 u100 100) u124 124),Z7054,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4426,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1144 u88 88),(R Z5223 u91 91),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5774 u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3056 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4632 u103 103),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1346,(R Z5342 u100 100),Z1346,Z1346⟩,⟨(R u60 Z2252 60),(R (R Z6310 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3452,(R (R (R Z7476 u16 16) u52 52) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z588 u16 16),(R Z4838 u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1496 93),Z5474,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),Z6755,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3759,(R Z7748 u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4230,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z990 24),(R (R Z4992 u91 91) u100 100),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u40 Z1829 40),(R (R Z5655 u91 91) u103 103),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2781 u120 120),(R Z7139 u52 52),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z276,(R Z4487 u91 91),Z276,Z276⟩,⟨(R Z1197 u88 88),(R (R Z5248 u91 91) u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2174,(R (R Z5970 u16 16) u80 80),Z2174,Z2174⟩,⟨Z3198,(R (R Z7401 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨Z488,(R Z4741 u100 100),Z488,Z488⟩,⟨Z1381,(R (R Z5374 u100 100) u103 103),Z1381,Z1381⟩,⟨(R (R Z2294 u100 100) u124 124),Z6366,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3500,(R Z7500 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R Z616 u80 80),(R Z4861 u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1531 93),Z5515,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3874,(R Z7781 u64 64),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4314,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1029,(R Z5021 u103 103),Z1029,Z1029⟩,⟨Z1968,(R Z5687 u91 91),Z1968,Z1968⟩,⟨Z2942,(R (R Z7192 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z310,Z4534,Z310,Z310⟩,⟨(R u24 Z1215 24),(R Z5275 u100 100),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2197,Z6050,Z2197,Z2197⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7434 u16 16) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z519,(R Z4787 u91 91),Z519,Z519⟩,⟨Z1425,Z5425,Z1425,Z1425⟩,⟨(R u109 Z2326 109),Z6494,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3575,Z7586,Z3575,Z3575⟩⟩,⟨⟨Z767,Z4892,Z767,Z767⟩,⟨(R u93 Z1593 93),(R Z5542 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R Z6851 u54 54),Z2522,Z2522⟩,⟨Z3994,(R (R Z7829 u55 55) u64 64),Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4070,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z920,(R Z4944 u103 103),Z920,Z920⟩,⟨Z1723,(R Z5587 u91 91),Z1723,Z1723⟩,⟨(R u113 Z2604 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z173,Z4379,Z173,Z173⟩,⟨Z1095,Z5202,Z1095,Z1095⟩,⟨(R u56 (R u40 Z2044 40) 56),Z5738,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z2999,(R (R Z7282 u52 52) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u24 Z356 24),(R Z4591 u103 103),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1327,Z5325,Z1327,Z1327⟩,⟨Z2238,(R Z6220 u55 55),Z2238,Z2238⟩,⟨Z3373,(R (R (R Z7457 u16 16) u55 55) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z564 u91 91),Z4820,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1484 93),(R Z5456 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R Z6630 u52 52),Z2382,Z2382⟩,⟨Z3707,(R (R Z7722 u52 52) u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4198,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z959,Z4972,Z959,Z959⟩,⟨Z1789,Z5618,Z1789,Z1789⟩,⟨(R u113 Z2713 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4450,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1148,Z5228,Z1148,Z1148⟩,⟨Z2150,(R Z5790 u103 103),Z2150,Z2150⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7326 u52 52),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4656,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,Z5347,Z1353,Z1353⟩,⟨(R u60 Z2258 60),(R (R (R Z6326 u16 16) u52 52) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3460,(R (R (R Z7480 u16 16) u54 54) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z595,(R Z4842 u91 91),Z595,Z595⟩,⟨(R u29 Z1501 29),(R Z5481 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u40 Z2446 40),Z6766,(R u40 Z2446 40),(R u40 Z2446 40)⟩,⟨Z3764,(R (R Z7754 u52 52) u54 54),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z87,Z4254,Z87,Z87⟩,⟨(R u24 Z995 24),(R Z4997 u91 91),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1871,(R Z5661 u91 91),Z1871,Z1871⟩,⟨(R Z2786 u120 120),(R Z7157 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z286,(R Z4493 u91 91),Z286,Z286⟩,⟨(R u24 Z1203 24),(R Z5253 u91 91),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2178,Z5990,Z2178,Z2178⟩,⟨Z3209,(R (R (R Z7406 u16 16) u54 54) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z500,Z4749,Z500,Z500⟩,⟨Z1385,Z5385,Z1385,Z1385⟩,⟨(R u109 Z2313 109),Z6394,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3506,Z7524,Z3506,Z3506⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4868 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5523 u91 91),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),Z6809,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3879,(R (R Z7786 u52 52) u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4322 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1036 u88 88),(R Z5030 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1973 u104 104),(R Z5696 u91 91),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u60 Z2959 60),(R (R (R Z7197 u16 16) u54 54) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z321,(R Z4555 u100 100),Z321,Z321⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5285 u103 103),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2210,(R Z6078 u52 52),Z2210,Z2210⟩,⟨Z3321,(R (R (R Z7439 u16 16) u54 54) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z525,Z4793,Z525,Z525⟩,⟨(R u60 Z1429 60),(R Z5433 u100 100),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2331 45),Z6528,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3613,(R Z7612 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R Z774 u80 80),Z4923,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1639,(R Z5546 u100 100),Z1639,Z1639⟩,⟨(R u113 Z2549 113),(R Z6855 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z4010 u100 100),(R (R (R Z7839 u52 52) u55 55) u64 64),(R Z4010 u100 100),(R Z4010 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4081 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R Z4954 u91 91),Z926,Z926⟩,⟨Z1737,(R Z5592 u91 91),Z1737,Z1737⟩,⟨(R u113 Z2614 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z181,(R Z4390 u103 103),Z181,Z181⟩,⟨Z1128,Z5209,Z1128,Z1128⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z5754 u100 100),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R u63 Z3018 63),(R (R Z7293 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u24 Z365 24),Z4604,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1332,(R Z5330 u100 100),Z1332,Z1332⟩,⟨Z2242,Z6244,Z2242,Z2242⟩,⟨Z3412,(R (R (R Z7468 u16 16) u52 52) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z569,Z4827,Z569,Z569⟩,⟨(R u93 Z1488 93),Z5462,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),(R Z6662 u52 52),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3722,(R Z7731 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4211,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z972,Z4980,Z972,Z972⟩,⟨(R Z1815 u100 100),(R Z5626 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2731,Z7085,Z2731,Z2731⟩⟩,⟨⟨(R u14 Z255 14),(R Z4470 u91 91),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1174 u55 55),Z5236,(R Z1174 u55 55),(R Z1174 u55 55)⟩,⟨Z2157,Z5809,Z2157,Z2157⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7364 u52 52),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z455,Z4688,Z455,Z455⟩,⟨Z1357,(R Z5356 u91 91),Z1357,Z1357⟩,⟨Z2269,(R (R (R Z6336 u16 16) u55 55) u80 80),Z2269,Z2269⟩,⟨Z3467,(R (R (R Z7484 u16 16) u55 55) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z605,(R Z4849 u100 100),Z605,Z605⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5488,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R Z2482 u104 104),(R (R Z6782 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3854,(R Z7763 u55 55),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4270,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1003,(R Z5004 u103 103),Z1003,Z1003⟩,⟨(R u109 Z1917 109),(R (R Z5666 u91 91) u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7162 u52 52) u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4515 u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u24 Z1207 24),Z5261,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2183,(R Z6016 u55 55),Z2183,Z2183⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z507 u78 78),Z4773,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1416,Z5403,Z1416,Z1416⟩,⟨(R u109 Z2317 109),Z6414,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3547,(R Z7535 u55 55),Z3547,Z3547⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4874,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1564 29),(R Z5527 u91 91),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),Z6837,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3883,Z7794,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4332 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1041 u88 88),Z5037,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u40 Z1978 40),(R Z5710 u100 100),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2978,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2978,Z2978⟩⟩,⟨⟨Z329,(R (R Z4559 u100 100) u103 103),Z329,Z329⟩,⟨Z1254,Z5293,Z1254,Z1254⟩,⟨Z2217,Z6114,Z2217,Z2217⟩,⟨Z3328,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z539,Z4802,Z539,Z539⟩,⟨Z1450,Z5437,Z1450,Z1450⟩,⟨(R u45 Z2335 45),(R Z6548 u52 52),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3619,(R Z7621 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4927 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1655 u80 80),Z5553,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2553 113),(R (R Z6869 u52 52) u54 54),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z4015,(R (R Z7843 u54 54) u55 55),Z4015,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4091 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,Z4961,Z932,Z932⟩,⟨(R Z1760 u100 100),(R Z5600 u103 103),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2626,(R (R Z7026 u52 52) u64 64),Z2626,Z2626⟩⟩,⟨⟨(R Z191 u100 100),Z4402,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1140,(R Z5214 u103 103),Z1140,Z1140⟩,⟨(R u109 Z2110 109),(R (R Z5766 u100 100) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R (R Z7301 u16 16) u52 52) u80 80),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4625 u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1342,Z5335,Z1342,Z1342⟩,⟨(R u60 Z2248 60),(R Z6270 u52 52),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3432,(R (R Z7472 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨Z579,Z4831,Z579,Z579⟩,⟨(R u93 Z1492 93),(R Z5467 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6710 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3739,(R Z7737 u55 55),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4219,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z985,Z4985,Z985,Z985⟩,⟨Z1822,Z5636,Z1822,Z1822⟩,⟨Z2777,(R Z7091 u55 55),Z2777,Z2777⟩⟩,⟨⟨(R u14 Z264 14),(R Z4478 u91 91),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1193,Z5241,Z1193,Z1193⟩,⟨Z2165,(R Z5830 u103 103),Z2165,Z2165⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7387 u52 52) u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z472 14),Z4737,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1368,(R Z5363 u100 100),Z1368,Z1368⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3493,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3493,Z3493⟩⟩,⟨⟨(R Z612 u80 80),Z4853,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5497,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z6787 u16 16) u52 52) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3864,(R Z7776 u52 52),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4294,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1019,(R Z5014 u100 100),Z1019,Z1019⟩,⟨Z1956,(R Z5675 u91 91),Z1956,Z1956⟩,⟨(R u113 Z2927 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4522 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R Z5269 u100 100) u103 103),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2187,Z6034,Z2187,Z2187⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z7418 u16 16) u54 54) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R Z511 u78 78),Z4778,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1420 60),Z5420,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2321 109),(R Z6434 u55 55),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3569,(R Z7555 u52 52),Z3569,Z3569⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4881 u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5535,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2517 113),Z6845,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3974,(R Z7820 u52 52),Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z159,Z4349,Z159,Z159⟩,⟨(R u29 Z1057 29),Z5194,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u56 (R u40 Z2033 40) 56),(R Z5717 u103 103),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨Z2990,(R Z7244 u55 55),Z2990,Z2990⟩⟩,⟨⟨Z340,(R Z4567 u100 100),Z340,Z340⟩,⟨(R u93 Z1287 93),Z5305,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,(R Z6154 u55 55),Z2223,Z2223⟩,⟨Z3339,(R (R (R Z7448 u16 16) u54 54) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z547,Z4806,Z547,Z547⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5445 u91 91),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6568 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3635,(R Z7696 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4932,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5561 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z6873 u52 52) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z4030,(R Z7852 u64 64),Z4030,Z4030⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28527 ok28527)
