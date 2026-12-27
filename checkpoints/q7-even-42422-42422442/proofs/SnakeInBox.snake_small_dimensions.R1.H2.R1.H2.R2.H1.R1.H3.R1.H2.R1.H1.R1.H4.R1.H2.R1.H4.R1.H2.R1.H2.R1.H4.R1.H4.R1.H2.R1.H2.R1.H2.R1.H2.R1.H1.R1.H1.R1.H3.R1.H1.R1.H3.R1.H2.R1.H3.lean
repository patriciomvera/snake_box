import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s30507 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 1153055656166457382) (lf 57349)) (node (lf 7046897713) (lf 711654506655629340) (lf 7046897713) (lf 7046897713)) (node (lf 44535120437257) (lf 123151745450060) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194637) (lf 7231871349203642138632) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731907717) (lf 810734798842003486) (lf 9076689904751377694788) (lf 9731907717)) (node (lf 35737416622097) (lf 774706000950558750) (lf 35737416622097) (lf 35737416622097)) (node (lf 62128917192721) (lf 137998239137806) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443539636) (lf 9002749775282748817420) (lf 16443539636) (lf 16443539636))) (node (node (lf 10035389073414974177288) (lf 109955995164726) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362543157) (lf 900814488306368556) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 1130512369127571492) (lf 1827037) (lf 1827037)) (node (lf 3244303) (lf 1153055655092715542) (lf 3244303) (lf 3244303))) (node (node (lf 1269899) (lf 702640712344371216) (lf 1269899) (lf 1269899)) (node (lf 11806208975238779568176) (lf 864790090139303988) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 1130533261996294212) (lf 1925351) (lf 1925351)) (node (lf 3391821) (lf 17181638744) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335443) (lf 900827137522073616) (lf 1044943972181000240) (lf 1335443)) (node (lf 59926672416805) (lf 8264916049926136627228) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906181) (lf 1130494775062216712) (lf 128107668906181) (lf 128107668906181)) (node (lf 13503521126143666995246) (lf 7305739390291907379208) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 42333143965709) (lf 963877533244899358) (lf 1044943972181082182) (lf 42333143965709)) (node (lf 16308936883) (lf 7379508364282998194206) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726246480931749908) (lf 1130531059751780372) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986815065) (lf 140746884251660) (lf 7986815065) (lf 7986815065))) (node (node (lf 29139004465171) (lf 105558753960000) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548467) (lf 1080958476085723180) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 1130511269750145062) (lf 6510321749) (lf 6510321749)) (node (lf 3522847) (lf 129753513033766) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572064459407374) (lf 7084324422609508073488) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 680003) (lf 8855401024664405458996) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 138004547862608) (lf 7852564549) (lf 7852564549)) (node (lf 3391835) (lf 9002758795676143108132) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221568645) (lf 774708756574732316) (lf 140753326932016) (lf 13221568645)) (node (lf 1062952877763674252) (lf 8264952078723155656732) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551710733) (lf 1130534357481406472) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722499121) (lf 9076689871766028861448) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 774704907479523460) (lf 1008900885470511148) (lf 1071984262045827152) (lf 774704907479523460)) (node (lf 134702591025331) (lf 7896071241543333707806) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116066455) (lf 13153894427) (lf 135804116066455) (lf 135804116066455)) (node (lf 208914994659388) (lf 9932505108) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 1237015) (lf 963880284506996808) (lf 1237015) (lf 1237015)) (node (lf 4362575925) (lf 95663149203502) (lf 4362575925) (lf 4362575925)) (node (lf 778327) (lf 138001863180336) (lf 778327) (lf 778327)) (node (lf 3391797) (lf 108863999754296) (lf 3391797) (lf 3391797))) (node (node (lf 88255274414894044026257412) (lf 7084360451406527102992) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 109964384813188) (lf 131948912148534) (lf 109964384813188) (lf 109964384813188)) (node (lf 7449927751) (lf 140754334580840) (lf 7449927751) (lf 7449927751)) (node (lf 3309923) (lf 9076897052742051069988) (lf 3309923) (lf 3309923)))) (node (node (node (lf 10134560903) (lf 89620667334684) (lf 1062950674377605176) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 900805693018800156) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040845455) (lf 828747552983023628) (lf 16040845455) (lf 16040845455)) (node (lf 16443662547) (lf 78074720927756) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938911367) (lf 1080959579020197934) (lf 8781713156148537688168) (lf 96217938911367)) (node (lf 65424767508503) (lf 8855446048566051340318) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973385289) (lf 16846274670) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 118757322850326) (lf 3195139) (lf 3195139))) (node (node (lf 14563860617) (lf 123156241842260) (lf 14563860617) (lf 14563860617)) (node (lf 1564735) (lf 1080959575597350958) (lf 1564735) (lf 1564735)) (node (lf 141302345490649) (lf 882806692436803640) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506497) (lf 118760544075846) (lf 3506497) (lf 3506497))) (node (node (lf 3825524773) (lf 8265006115321614434320) (lf 3825524773) (lf 3825524773)) (node (lf 14430036103) (lf 1008911876090396736) (lf 14430036103) (lf 14430036103)) (node (lf 7584161865) (lf 101164197019656) (lf 7584161865) (lf 7584161865)) (node (lf 3449251) (lf 9076626837863919976486) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 878287698908119056) (lf 1044936275599491120) (lf 1106053)) (node (lf 1400875) (lf 711654508668895260) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 1080987063388209228) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315497005) (lf 9002758780282980319240) (lf 7315497005) (lf 7315497005))) (node (node (lf 900799099506311300) (lf 107212987351070) (lf 1062957271447371844) (lf 900799099506311300)) (node (lf 3288702993) (lf 774706002963824670) (lf 3288702993) (lf 3288702993)) (node (lf 16309215443) (lf 1130531059349127182) (lf 16309215443) (lf 16309215443)) (node (lf 974903) (lf 7969741114352389636108) (lf 974903) (lf 974903))) (node (node (lf 79724123619464) (lf 117658683621430) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526453) (lf 1008900880973873196) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 1062939682415673380) (lf 1810587) (lf 1810587)) (node (lf 3211543) (lf 11006509092) (lf 3211543) (lf 3211543))) (node (node (lf 10478164998020038606860) (lf 6420178585559972954128) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047669808) (lf 900818886621462580) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990891) (lf 1130538759554515012) (lf 1990891) (lf 1990891)) (node (lf 3211601) (lf 17181769832) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 107212048072720) (lf 130849266335792) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 7084333436405832597532) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044953874296258756) (lf 1130504670667014152) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040943791) (lf 882780299124572168) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720907) (lf 783720904101576748) (lf 1107994367903793222) (lf 86321394720907)) (node (lf 31339638579221) (lf 8264952079822667284510) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106488855) (lf 882790749182656534) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852597305) (lf 9530114062) (lf 7852597305) (lf 7852597305))) (node (node (lf 46732801187861) (lf 1008911880586788928) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564851) (lf 8265105209906579554348) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 1130522264866586662) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 17181229094) (lf 3309863) (lf 3309863))) (node (node (lf 999903581552459918) (lf 7895981161854204739600) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1728707) (lf 105558753935414) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 135250333057104) (lf 15638241477) (lf 15638241477)) (node (lf 3539291) (lf 1098968476816900132) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074183301) (lf 810737553593761820) (lf 140753863868464) (lf 11074183301)) (node (lf 26941189349415) (lf 85767007682588) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 140754333794312) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577312605488242360368) (lf 1062924286098538504) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9961448974183116652550) (lf 95668450803758) (lf 140753326932048) (lf 9961448974183116652550)) (node (lf 134702859493557) (lf 900806792530427934) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076770979996205891734) (lf 13288824902) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014640652350) (lf 134150351650836) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10256777044238822162438) (lf 1080973874818842696) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074925) (lf 7379562416274619760686) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 16844980272) (lf 1843423) (lf 1843423)) (node (lf 3473719) (lf 134152767569976) (lf 3473719) (lf 3473719))) (node (node (lf 1026919682631049378) (lf 8264952072126085890064) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 1008923970718318646) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 140753998102555) (lf 16040927463) (lf 16040927463)) (node (lf 3309933) (lf 882796790993518630) (lf 3309933) (lf 3309933)))) (node (node (node (lf 11208351879) (lf 963856087936163868) (lf 140749837041720) (lf 11208351879)) (node (lf 855780147877691534) (lf 85767544733724) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130856783528078) (lf 85221547048972) (lf 130856783528078) (lf 130856783528078)) (node (lf 16309182643) (lf 666609716033650700) (lf 16309182643) (lf 16309182643))) (node (node (lf 6420178585566483398790) (lf 98961684070435) (lf 1153055660864077932) (lf 6420178585566483398790)) (node (lf 93694038668630720082395158) (lf 783720898263105580) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272279) (lf 16846340214) (lf 15101272279) (lf 15101272279)) (node (lf 3293443) (lf 882787994900496406) (lf 3293443) (lf 3293443))) (node (node (lf 14564139157) (lf 1008923970718318659) (lf 14564139157) (lf 14564139157)) (node (lf 532543) (lf 8265105211006091182126) (lf 532543) (lf 532543)) (node (lf 140752589668572) (lf 1044936279022436408) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195205) (lf 135253218738246) (lf 3195205) (lf 3195205))) (node (node (lf 3288653833) (lf 8265042144118633463824) (lf 3288653833) (lf 3288653833)) (node (lf 44535120453701) (lf 8855446067257749012544) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789388489) (lf 118756383326216) (lf 132506789388489) (lf 132506789388489)) (node (lf 3219847) (lf 9002893904764476096550) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 774708755769425936) (lf 891820483057057840) (lf 1597573)) (node (lf 15772000427) (lf 6420241642551826022428) (lf 15772000427) (lf 15772000427)) (node (lf 99135164195684672269221896) (lf 8855446079352376918102) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 131957302051044) (lf 882780298319101960) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624254603) (lf 900806791725080606) (lf 8560262135479863541828) (lf 13624254603)) (node (lf 62125695672337) (lf 7084333437505344225310) (lf 62125695672337) (lf 62125695672337)) (node (lf 64327135158293) (lf 10403086356) (lf 64327135158293) (lf 64327135158293)) (node (lf 135805928259798) (lf 1062926485121531916) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 9731948680) (lf 123151745310774) (lf 9731948680) (lf 9731948680)) (node (lf 499755) (lf 7896071249239915102252) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 1130537657895387172) (lf 1826971) (lf 1826971)) (node (lf 3440925) (lf 134151425392676) (lf 3440925) (lf 3440925))) (node (node (lf 990895282651873428) (lf 7379409277394614468624) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115624304824) (lf 98961684267060) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990819) (lf 1044943975603830854) (lf 1990819) (lf 1990819)) (node (lf 3424597) (lf 135255903092846) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483134469) (lf 1008885487811190800) (lf 1062968266563715120) (lf 2483134469)) (node (lf 130303739125925) (lf 7895990175650529263644) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296258696) (lf 85221278613512) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129856946281) (lf 9002893888271801679880) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95117487743109) (lf 107213926875180) (lf 9003056051943247773766) (lf 95117487743109)) (node (lf 64325255864341) (lf 86866519310366) (lf 64325255864341) (lf 64325255864341)) (node (lf 103366625961301253300994070) (lf 16845668388) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1693418338862825528) (lf 17181032462) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10537312403) (lf 1080969471201927232) (lf 10537312403) (lf 10537312403)) (node (lf 1466539) (lf 810743595539005486) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 1130533259983028262) (lf 6241755165) (lf 6241755165)) (node (lf 3375405) (lf 14496235568) (lf 3375405) (lf 3375405))) (node (node (lf 352291) (lf 783705503623921680) (lf 352291) (lf 352291)) (node (lf 46734412128261) (lf 109956263641142) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 1130533263338471512) (lf 15906676901) (lf 15906676901)) (node (lf 3440993) (lf 8560172045895129923620) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1543577607) (lf 107212853133340) (lf 7969876246530466807864) (lf 1543577607)) (node (lf 61026184060943) (lf 1080949679992520732) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947084) (lf 10403020812) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 141303419363561) (lf 8560262102494514708488) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 87420906365063) (lf 878307492130979886) (lf 140753998102608) (lf 87420906365063)) (node (lf 6936804533563976614036) (lf 963857187447865374) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 14496235547) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419248833) (lf 9002758786880050085908) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 14429708439) (lf 117658683621452) (lf 14429708439) (lf 14429708439)) (node (lf 499757) (lf 8265006131814288850990) (lf 499757) (lf 499757)) (node (lf 1826975) (lf 129752774836272) (lf 1826975) (lf 1826975)) (node (lf 3391803) (lf 13153992772) (lf 3391803) (lf 3391803))) (node (node (lf 3691372583) (lf 79169937915920) (lf 3691372583) (lf 3691372583)) (node (lf 98531217821732469624815622) (lf 900825484228100160) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 78074452492296) (lf 16577847527) (lf 16577847527)) (node (lf 3375473) (lf 1098969576328527910) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13356032135) (lf 1080949679992627228) (lf 9003056044246666379320) (lf 13356032135)) (node (lf 1071961176664227982) (lf 963856087936303132) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843418185) (lf 1044920335097200652) (lf 62127843418185) (lf 62127843418185)) (node (lf 958549) (lf 9395634188) (lf 958549) (lf 958549))) (node (node (lf 26939175854089) (lf 1008905279020490804) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407757334) (lf 810742494550982700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778333) (lf 747687708499165220) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 7231952421693516349462) (lf 3514795) (lf 3514795))) (node (node (lf 118759605059732) (lf 1080987063388209187) (lf 118759605059732) (lf 118759605059732)) (node (lf 4228243487) (lf 900818886352879668) (lf 4228243487) (lf 4228243487)) (node (lf 876647) (lf 1130512371275055172) (lf 876647) (lf 876647)) (node (lf 3162439) (lf 15838576720) (lf 3162439) (lf 3162439))) (node (node (lf 7046750217) (lf 963849490866536464) (lf 7046750217) (lf 7046750217)) (node (lf 48933703852103) (lf 1080973869248512072) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108541542600) (lf 135249057988616) (lf 128108541542600) (lf 128108541542600)) (node (lf 3441021) (lf 1107976775717748774) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597575) (lf 810737552788455440) (lf 1098986069003108400) (lf 1597575)) (node (lf 26941055131685) (lf 7379472334386467536924) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 16845438984) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307833233580) (lf 1044909887320358920) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1155085) (lf 89620801552414) (lf 9076843027138708570180) (lf 1155085)) (node (lf 62126769446929) (lf 7895990176750040891422) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327135043605) (lf 137998641790996) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577773782) (lf 7305793435686459179020) (lf 16577773782) (lf 16577773782))) (node (node (lf 12013707411) (lf 900827140743299136) (lf 12013707411) (lf 12013707411)) (node (lf 516123) (lf 8265042159511796252716) (lf 516123) (lf 516123)) (node (lf 2056395) (lf 137999849750566) (lf 2056395) (lf 2056395)) (node (lf 3359007) (lf 101166210285606) (lf 3359007) (lf 3359007))) (node (node (lf 10551816850382935736334) (lf 8855148803294062952464) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 140750441906360) (lf 963869282075836468) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047258181) (lf 138003205521488) (lf 7047258181) (lf 7047258181)) (node (lf 3424599) (lf 17181884534) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630814725) (lf 1080971122617221136) (lf 1062977062656868400) (lf 4630814725)) (node (lf 130304812884109) (lf 7379508363183486566428) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925323) (lf 1044920334828765192) (lf 1925323) (lf 1925323)) (node (lf 62129856913457) (lf 7969885227341442498568) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 702640716170477700) (lf 94568939356204) (lf 1044953867785797712) (lf 702640716170477700)) (node (lf 93091568025198314593337364) (lf 1080950779504148510) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881991) (lf 1269808) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056435) (lf 140747018207246) (lf 2056435) (lf 2056435))) (node (node (lf 12147990677) (lf 109956800512035) (lf 12147990677) (lf 12147990677)) (node (lf 2056363) (lf 8855247898978539700270) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 1130538757541249062) (lf 1826911) (lf 1826911)) (node (lf 3359023) (lf 16375513136) (lf 3359023) (lf 3359023))) (node (node (lf 1400995) (lf 783705505637187600) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 1080973869248479286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1071984265065775208) (lf 1892455) (lf 1892455)) (node (lf 3539297) (lf 8781695104366632828964) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4764852231) (lf 900827138327379996) (lf 8560181064089500958776) (lf 4764852231)) (node (lf 91276186993368266130636814) (lf 7896071240443822080028) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13624729743) (lf 747682759690207244) (lf 13624729743) (lf 13624729743)) (node (lf 140753663541480) (lf 9003056017858387312648) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745239183) (lf 963865988708352046) (lf 9076843038133824847960) (lf 11745239183)) (node (lf 9002857884217955877012) (lf 1008893184392724510) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 16846225512) (lf 6510288983) (lf 6510288983)) (node (lf 141303352131776) (lf 7969876226739257507860) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 963857191810515078) (lf 131948912148547) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559197) (lf 8265042160611307880494) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457348696) (lf 138005084799024) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3350935) (lf 134153572876356) (lf 3350935) (lf 3350935))) (node (node (lf 1035923583015338118) (lf 1080943082922754064) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512007) (lf 963875879145537600) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 675614716265152520) (lf 16577781927) (lf 16577781927)) (node (lf 3252619) (lf 7305739406784581795878) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205138888510980100) (lf 878296495940796446) (lf 1153055657374416952) (lf 9740205138888510980100)) (node (lf 62125695688749) (lf 8855401011470265925660) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418129) (lf 1130537656284774412) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443654372) (lf 134149814779916) (lf 16443654372) (lf 16443654372))) (node (node (lf 44531361882121) (lf 105564055535670) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655861) (lf 7896017206044386557996) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 1130504672546062372) (lf 778315) (lf 778315)) (node (lf 3227913) (lf 891795194960723990) (lf 3227913) (lf 3227913))) (node (node (lf 253979) (lf 702640710331105296) (lf 253979) (lf 253979)) (node (lf 12953575583) (lf 1008905279020384308) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 1130522266879852612) (lf 1925349) (lf 1925349)) (node (lf 3342663) (lf 2097232) (lf 3342663) (lf 3342663))) (node (node (lf 3825508361) (lf 8855446040869469945872) (lf 3825508361) (lf 3825508361)) (node (lf 48933166964745) (lf 8265105225299742343240) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 7969732104954111623176) (lf 16040960235) (lf 16040960235)) (node (lf 3359103) (lf 9003056034351061729318) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 90117) (lf 3506559) (lf 1153056755678101542) (lf 90117)) (node (lf 7046832137) (lf 7084261378811794538524) (lf 7046832137) (lf 7046832137)) (node (lf 57730333745221) (lf 131948912214092) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584194605) (lf 7305658325498614562824) (lf 7584194605) (lf 7584194605))) (node (node (lf 110510650499205) (lf 878300893987373086) (lf 1153030369411907652) (lf 110510650499205)) (node (lf 62126769446959) (lf 7084324430306089467934) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716473473078755400) (lf 882790748645785614) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 2023543) (lf 747674507178983436) (lf 2023543) (lf 2023543))) (node (node (lf 10035389090457605750796) (lf 13086851126) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362543157) (lf 94563100704812) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 1130522264732368932) (lf 1810643) (lf 1810643)) (node (lf 3457297) (lf 91270471270436) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 8264843985735028801552) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568176) (lf 7896071253637961613364) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 1071964473856475204) (lf 1990887) (lf 1990887)) (node (lf 3457357) (lf 129757942218856) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 89619861962768) (lf 118753162035248) (lf 1597587)) (node (lf 59926672416781) (lf 8855211860285916020764) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502109321) (lf 85221278351368) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194347) (lf 828737103596027912) (lf 16175194347) (lf 16175194347))) (node (node (lf 42334217707533) (lf 1008893184392585246) (lf 1062958370958999622) (lf 42334217707533)) (node (lf 16308920467) (lf 810734799445983262) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400518164) (lf 1130537656821645332) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986815033) (lf 9076897039547911536652) (lf 7986815033) (lf 7986815033))) (node (node (lf 46731190509587) (lf 107215269298240) (lf 46731190509587) (lf 46731190509587)) (node (lf 1548459) (lf 963864884029325356) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 91269867634726) (lf 6510321741) (lf 6510321741)) (node (lf 3195173) (lf 130853024677926) (lf 3195173) (lf 3195173))) (node (node (lf 855771350710796430) (lf 7379472327789397770256) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1614019) (lf 8855446060660679245876) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 138004682096720) (lf 6778560549) (lf 6778560549)) (node (lf 3440987) (lf 1153012775078117412) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000375941) (lf 783715955829489692) (lf 1108016358136594480) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 8855247889082935050268) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 1130537656016338952) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129454063665) (lf 1153030365385375752) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 1080958479508570156) (lf 1108013059601662032) (lf 1171471)) (node (lf 134702322573477) (lf 8265006123018195828766) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061571270) (lf 13154607172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 208914457788476) (lf 107762072190996) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 47830836371463) (lf 1008916274136809539) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362575917) (lf 963865983540707374) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 108862053597232) (lf 6376054815) (lf 6376054815)) (node (lf 3424565) (lf 12348686392) (lf 3424565) (lf 3424565))) (node (node (lf 99517413499013) (lf 7379508356586416799760) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026930679425286276) (lf 117653516222518) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 1130537662727225452) (lf 7449927719) (lf 7449927719)) (node (lf 3342691) (lf 1153055656032239652) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11208302727) (lf 85767544659996) (lf 1071957873766563896) (lf 11208302727)) (node (lf 105015105872015) (lf 7896107269240841109532) (lf 105015105872015) (lf 105015105872015)) (node (lf 130856783528134) (lf 882790748511567884) (lf 130856783528134) (lf 130856783528134)) (node (lf 16443662515) (lf 1152999579327774732) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671480967) (lf 98966985687092) (lf 1153051262549065832) (lf 10671480967)) (node (lf 30239992635415) (lf 6641611587432091074604) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288969) (lf 16375832692) (lf 6510288969) (lf 6510288969)) (node (lf 3219847) (lf 135249997512726) (lf 3219847) (lf 3219847))) (node (node (lf 14564139159) (lf 123151745450051) (lf 14564139159) (lf 14564139159)) (node (lf 4362592311) (lf 963865983540953134) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474265) (lf 1130511270958104632) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522881) (lf 127556637229126) (lf 3522881) (lf 3522881))) (node (node (lf 2617548809) (lf 8855301925681393827856) (lf 2617548809) (lf 2617548809)) (node (lf 15503777927) (lf 1080969471202066496) (lf 15503777927) (lf 15503777927)) (node (lf 925801) (lf 107761266884616) (lf 925801) (lf 925801)) (node (lf 3506553) (lf 1153022670817132582) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 734173610343907344) (lf 1098979471933243440) (lf 1138821)) (node (lf 3154485291) (lf 7895918118056491204636) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852041) (lf 1008923970718318676) (lf 48933703852041) (lf 48933703852041)) (node (lf 110016382146554406048989228) (lf 9076545756577952743432) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1138699) (lf 864780749256523806) (lf 1071964470836330564) (lf 1138699)) (node (lf 7583703085) (lf 8264916051025648255006) (lf 7583703085) (lf 7583703085)) (node (lf 14430134419) (lf 1098963530759962638) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 828739301008605196) (lf 7986798679) (lf 7986798679))) (node (node (lf 79724123619464) (lf 117653516083254) (lf 79724123619464) (lf 79724123619464)) (node (lf 12886417588) (lf 1080958476085542956) (lf 12886417588) (lf 12886417588)) (node (lf 1827027) (lf 1130533259848810532) (lf 1827027) (lf 1827027)) (node (lf 3277079) (lf 118758262374436) (lf 3277079) (lf 3277079))) (node (node (lf 85837127663780156267462668) (lf 6641539514444890226704) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187618913452080) (lf 900818887158333492) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925315) (lf 108862053679174) (lf 1925315) (lf 1925315)) (node (lf 3244369) (lf 134156257230956) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 963849490866397200) (lf 135247849717808) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 7379481341585722294300) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 972888033719779464) (lf 882790748243132424) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911023) (lf 7969876220142187741192) (lf 16040911023) (lf 16040911023))) (node (node (lf 95117487743115) (lf 878297596391964716) (lf 8560262136579375169606) (lf 95117487743115)) (node (lf 29140480991253) (lf 8855247890182446678046) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254295) (lf 1044920335768289302) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852466233) (lf 130851414065166) (lf 7852466233) (lf 7852466233))) (node (node (lf 46732801122309) (lf 1008911876090257472) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564843) (lf 8855446056262632734764) (lf 1564843) (lf 1564843)) (node (lf 761941) (lf 1044926383417786406) (lf 761941) (lf 761941)) (node (lf 3326247) (lf 12348489776) (lf 3326247) (lf 3326247))) (node (node (lf 8191210140077751713934) (lf 8264916043329066860560) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 963875879145439286) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 138005219033168) (lf 15638241445) (lf 15638241445)) (node (lf 3318163) (lf 140748494602276) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 810733699330375708) (lf 140753998102576) (lf 13221666949)) (node (lf 61026184060971) (lf 85767544553500) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114947140) (lf 1130481581190922252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312604388730732592) (lf 1071931485487497224) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 87420906365067) (lf 107214061092910) (lf 1108016358136594512) (lf 87420906365067)) (node (lf 101716973625493) (lf 8265042151815214858270) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 16845946950) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014640521278) (lf 135249863294996) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10671546515) (lf 10939433036) (lf 10671546515) (lf 10671546515)) (node (lf 4094074909) (lf 864786791067549742) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 138003205521456) (lf 15101321375) (lf 15101321375)) (node (lf 3506487) (lf 135252279214136) (lf 3506487) (lf 3506487))) (node (node (lf 1026915284114751620) (lf 8855247882485865283600) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736550504451858498) (lf 1080981565829988406) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577798375) (lf 140753998405750) (lf 16577798375) (lf 16577798375)) (node (lf 3162479) (lf 91264834207782) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13355835527) (lf 963877533110681628) (lf 8560262128882793775160) (lf 13355835527)) (node (lf 1071961176664260774) (lf 963856087936237596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130856783495310) (lf 137998105182220) (lf 130856783495310) (lf 130856783495310)) (node (lf 9224480056519836713138) (lf 7969660049559096819724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 98966985932852) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 783720898799976492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384969) (lf 2097179) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 972859988790083606) (lf 3416479) (lf 3416479))) (node (node (lf 14564139145) (lf 1008923977362178134) (lf 14564139145) (lf 14564139145)) (node (lf 4228309039) (lf 8855401021365870575662) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668568) (lf 1130531062167699512) (lf 140752589668568) (lf 140752589668568)) (node (lf 3227973) (lf 17181491270) (lf 3227973) (lf 3227973))) (node (node (lf 7046832167) (lf 8855337954478412857360) (lf 7046832167) (lf 7046832167)) (node (lf 48933166964805) (lf 109956800544840) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080992019110461640) (lf 127552476479496) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375485) (lf 891803991053746214) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138823) (lf 878296495001272336) (lf 107757508788272) (lf 1138823)) (node (lf 11745452171) (lf 6641602571436743295004) (lf 11745452171) (lf 11745452171)) (node (lf 99135754527523827993837576) (lf 698134917183275016) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1080994218402152620) (lf 891787497708060680) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11476787339) (lf 900827138461597726) (lf 9002983993249698086980) (lf 11476787339)) (node (lf 4362477585) (lf 7379481342685233922078) (lf 4362477585) (lf 4362477585)) (node (lf 64327403610181) (lf 738675560972320788) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577872102) (lf 1098955282677366796) (lf 16577872102) (lf 16577872102))) (node (node (lf 9731932296) (lf 123158389325878) (lf 9731932296) (lf 9731932296)) (node (lf 499739) (lf 8265006130714777223212) (lf 499739) (lf 499739)) (node (lf 1728715) (lf 1130538757407031332) (lf 1728715) (lf 1728715)) (node (lf 3473693) (lf 135250937036836) (lf 3473693) (lf 3473693))) (node (node (lf 990895282651873420) (lf 711647911062257680) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151800) (lf 963869282075770932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 1130531063107223622) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3539285) (lf 17181818990) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630618117) (lf 1008913528579162128) (lf 1071975465952673840) (lf 4630618117)) (node (lf 103915460010125) (lf 8264925057125391384604) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044953874296242312) (lf 137997836746760) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129856946257) (lf 9076680864566774104072) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 95118293082253) (lf 864785697394393132) (lf 1153049061244076102) (lf 95118293082253)) (node (lf 64324987297813) (lf 86867056181278) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 11141341222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693418338862694456) (lf 1153012773601722382) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 12147925139) (lf 109956263641123) (lf 12147925139) (lf 12147925139)) (node (lf 1466523) (lf 810743596075876398) (lf 1466523) (lf 1466523)) (node (lf 761885) (lf 1130534359494672422) (lf 761885) (lf 761885)) (node (lf 3391789) (lf 15570108464) (lf 3391789) (lf 3391789))) (node (node (lf 417827) (lf 7084333429808762830864) (lf 417827) (lf 417827)) (node (lf 97926681115943860034904130) (lf 109956800512054) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547845) (lf 1130537661385048152) (lf 16443547845) (lf 16443547845)) (node (lf 3473761) (lf 9002893903664964468772) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2617319431) (lf 864780749122306076) (lf 8560172056890246201400) (lf 2617319431)) (node (lf 61026049810471) (lf 7379562406379015110684) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939107644646129676) (lf 16845471756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 141303419347177) (lf 8707836055084459556872) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956871) (lf 95668450983982) (lf 8707908156658962727000) (lf 9731956871)) (node (lf 9002857885867424759972) (lf 1008893184392658974) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106603593) (lf 14496784472) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248944352) (lf 891794094777827348) (lf 17248944352) (lf 17248944352))) (node (node (lf 14429642887) (lf 117653516156995) (lf 14429642887) (lf 14429642887)) (node (lf 499741) (lf 900815588086579246) (lf 499741) (lf 499741)) (node (lf 1843297) (lf 138004547862576) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 118760409858116) (lf 3473723) (lf 3473723))) (node (node (lf 88859811120685952352403462) (lf 79170474786832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504384708614) (lf 7896107289032050409536) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 639585917098639368) (lf 16040911047) (lf 16040911047)) (node (lf 3408241) (lf 1107976775717486630) (lf 3408241) (lf 3408241)))) (node (node (node (lf 7305658333200028598407) (lf 1080971123422527516) (lf 9076843020541638803512) (lf 7305658333200028598407)) (node (lf 3288719405) (lf 1008892084881096732) (lf 3288719405) (lf 3288719405)) (node (lf 44535388905489) (lf 1130531059214909452) (lf 44535388905489) (lf 44535388905489)) (node (lf 958517) (lf 107761535320076) (lf 958517) (lf 958517))) (node (node (lf 44531361898505) (lf 1008913530995081268) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515577) (lf 7084360466799689891884) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 1130494776941264932) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 828744800177422358) (lf 3547567) (lf 3547567))) (node (node (lf 118759605059720) (lf 5829873768000938803216) (lf 118759605059720) (lf 118759605059720)) (node (lf 516143) (lf 98961147215924) (lf 516143) (lf 516143)) (node (lf 843811) (lf 107762542051396) (lf 843811) (lf 843811)) (node (lf 3211591) (lf 15972810832) (lf 3211591) (lf 3211591))) (node (node (lf 3825606693) (lf 1008885487811330064) (lf 3825606693) (lf 3825606693)) (node (lf 57729796874311) (lf 963880277192114248) (lf 57729796874311) (lf 57729796874311)) (node (lf 131957033582792) (lf 17180983304) (lf 131957033582792) (lf 131957033582792)) (node (lf 3473789) (lf 8560262118987189125158) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204363) (lf 864780748316999696) (lf 1107993268392067120) (lf 1204363)) (node (lf 59926672416811) (lf 774704902915325980) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906183) (lf 738675560167014408) (lf 128107668906183) (lf 128107668906183)) (node (lf 131957302001836) (lf 1098953083654111240) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 24740957888523) (lf 86867056287774) (lf 8781713136357328388164) (lf 24740957888523)) (node (lf 1466419) (lf 8264925058224903012382) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 85222083919892) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913385) (lf 7969876222341210996748) (lf 7986913385) (lf 7986913385))) (node (node (lf 14161191059) (lf 105564055633984) (lf 14161191059) (lf 14161191059)) (node (lf 417835) (lf 94563637755948) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 828753601303609382) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 11140726822) (lf 3408159) (lf 3408159))) (node (node (lf 10551960965571011592206) (lf 6420241635954756255760) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 1008905279020630068) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 127553751547984) (lf 7852630117) (lf 7852630117)) (node (lf 3490135) (lf 6789149506826970382372) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9463472261) (lf 734173611149213724) (lf 1071984262045827120) (lf 9463472261)) (node (lf 846771849111306380) (lf 810733699934355484) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663115) (lf 1130531058946473992) (lf 1663115) (lf 1663115)) (node (lf 62129856716849) (lf 8560181037701221892104) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 774698310208405636) (lf 107213927055404) (lf 1062968266563715152) (lf 774698310208405636)) (node (lf 93091568025198314593222676) (lf 7379562407478526738462) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415303) (lf 2056240) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056427) (lf 140747018469390) (lf 2056427) (lf 2056427))) (node (node (lf 12147925125) (lf 109956800512067) (lf 12147925125) (lf 12147925125)) (node (lf 2056347) (lf 864786790262161454) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 140754334040102) (lf 6510338135) (lf 6510338135)) (node (lf 3408175) (lf 16509747248) (lf 3408175) (lf 3408175))) (node (node (lf 1466531) (lf 8264925050528321617936) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 5637767222) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 1130534363923857512) (lf 7449944167) (lf 7449944167)) (node (lf 3162467) (lf 9003056033251550101540) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2617434119) (lf 89620667269148) (lf 9076689898154307928120) (lf 2617434119)) (node (lf 91277957943850287122169894) (lf 8265006121918684200988) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040681615) (lf 1130494775330652172) (lf 16040681615) (lf 16040681615)) (node (lf 140753663525096) (lf 9076842994153359736840) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 96217938911371) (lf 963877534318641198) (lf 8781713147352444665944) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 1080950779504394270) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401673) (lf 15838961772) (lf 5973401673) (lf 5973401673)) (node (lf 141303352131776) (lf 9003056024455457079316) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10134659209) (lf 131954482479180) (lf 10134659209) (lf 10134659209)) (node (lf 12685058221) (lf 95663149383726) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 138005219033136) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375425) (lf 135253084520516) (lf 3375425) (lf 3375425))) (node (node (lf 126455045701766) (lf 7379562399781945344016) (lf 126455045701766) (lf 126455045701766)) (node (lf 127008023060679) (lf 1008911876090331200) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 90169080578056) (lf 15503777959) (lf 15503777959)) (node (lf 3375481) (lf 828753596270444582) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9731907719) (lf 783715955963707422) (lf 7969885260326791331908) (lf 9731907719)) (node (lf 4362477615) (lf 8855446047466539712540) (lf 4362477615) (lf 4362477615)) (node (lf 62128917192777) (lf 1130538755796418572) (lf 62128917192777) (lf 62128917192777)) (node (lf 134706416615604) (lf 135249326424076) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 44533509398541) (lf 105557613084726) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362543159) (lf 8264952087519248678956) (lf 4362543159) (lf 4362543159)) (node (lf 778267) (lf 882795697320525860) (lf 778267) (lf 778267)) (node (lf 3326217) (lf 9002902903167637831702) (lf 3326217) (lf 3326217))) (node (node (lf 1286299) (lf 7084252365015470014480) (lf 1286299) (lf 1286299)) (node (lf 12819226783) (lf 1080962874132054068) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 1044942876092203076) (lf 1990885) (lf 1990885)) (node (lf 3375433) (lf 127557845188696) (lf 3375433) (lf 3375433))) (node (node (lf 7046897701) (lf 6346391615862070296604) (lf 7046897701) (lf 7046897701)) (node (lf 57729259986953) (lf 8855401035659521736776) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 9002749773083725561864) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3383707) (lf 1153049059096592422) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 882806686598234160) (lf 286725)) (node (lf 7046897673) (lf 7379409283991684235292) (lf 7046897673) (lf 7046897673)) (node (lf 48933166948361) (lf 1008923970718318668) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722466349) (lf 747672310303211528) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13490004101) (lf 89620801306654) (lf 972885277557784644) (lf 13490004101)) (node (lf 62125695688721) (lf 7379472335485979164702) (lf 62125695688721) (lf 62125695688721)) (node (lf 12396716465226405969936) (lf 85221681266702) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7986896983) (lf 7231871351402665394188) (lf 7986896983) (lf 7986896983))) (node (node (lf 10035389090457605734408) (lf 5637693494) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 466997) (lf 94563637575724) (lf 466997) (lf 466997)) (node (lf 1810635) (lf 1044925283906158628) (lf 1810635) (lf 1810635)) (node (lf 3195157) (lf 11006246948) (lf 3195157) (lf 3195157))) (node (node (lf 10478020865789331144716) (lf 8855139796094808195088) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1441187619047702584) (lf 8265006135112823734324) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 1130537660042870852) (lf 1892547) (lf 1892547)) (node (lf 3490125) (lf 134155988795496) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7158066364012550996100) (lf 107212048007184) (lf 127550328799280) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 6641611578635998052380) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 137997836484616) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194343) (lf 9076626821371245559816) (lf 16175194343) (lf 16175194343))) (node (node (lf 42333143932933) (lf 1080950779504255006) (lf 1071965570347958342) (lf 42333143932933)) (node (lf 1089970077883973778) (lf 810734799982854174) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1761367) (lf 16845553686) (lf 1761367) (lf 1761367)) (node (lf 7986683961) (lf 91268994875406) (lf 7986683961) (lf 7986683961))) (node (node (lf 46732801122323) (lf 963875879145463872) (lf 46732801122323) (lf 46732801122323)) (node (lf 1548443) (lf 1008900880974118956) (lf 1548443) (lf 1548443)) (node (lf 794717) (lf 137999850012710) (lf 794717) (lf 794717)) (node (lf 3309861) (lf 134151559610406) (lf 3309861) (lf 3309861))) (node (node (lf 999886538786652302) (lf 774698305845559312) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630403) (lf 900825483422728246) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 134150821412944) (lf 15906709733) (lf 15906709733)) (node (lf 3473755) (lf 828752495148138532) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074117765) (lf 783712101566103580) (lf 140753461166128) (lf 11074117765)) (node (lf 1062952877763625100) (lf 864776894657511452) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388872717) (lf 1130538755527983112) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992432) (lf 972852292208951304) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 25840603766799) (lf 1080971124496269356) (lf 140753058463824) (lf 25840603766799)) (node (lf 103916265447589) (lf 8855301933377975222302) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 16845930564) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711431637323710524) (lf 108861583835156) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 47832447049751) (lf 1008916280780783688) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575901) (lf 1008901980485500974) (lf 4362575901) (lf 4362575901)) (node (lf 778271) (lf 138001997414448) (lf 778271) (lf 778271)) (node (lf 3359031) (lf 118759604551736) (lf 3359031) (lf 3359031))) (node (node (lf 125906229502117) (lf 810727102864588816) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 123151745450038) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798631) (lf 1130538762775740532) (lf 7986798631) (lf 7986798631)) (node (lf 3178861) (lf 1153056755543883812) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13355786375) (lf 107212853379100) (lf 1098979471933440056) (lf 13355786375)) (node (lf 131404458746023) (lf 8265042150715703230492) (lf 131404458746023) (lf 131404458746023)) (node (lf 122059348295822) (lf 1130511268005314572) (lf 122059348295822) (lf 122059348295822)) (node (lf 16577880275) (lf 6124985642184786214924) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 864790095440904244) (lf 9076897090125446414440) (lf 11745222791)) (node (lf 65424633258007) (lf 783720896786710572) (lf 65424633258007) (lf 65424633258007)) (node (lf 12691792317210438565960) (lf 16846323828) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3227907) (lf 17181098006) (lf 3227907) (lf 3227907))) (node (node (lf 12416360585) (lf 123158389325908) (lf 12416360585) (lf 12416360585)) (node (lf 4362592303) (lf 1008901980485746734) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095064) (lf 101165472284728) (lf 123709958095064) (lf 123709958095064)) (node (lf 3547567) (lf 129755660517446) (lf 3547567) (lf 3547567))) (node (node (lf 7046750245) (lf 900799095412162576) (lf 7046750245) (lf 7046750245)) (node (lf 8486466154191170060422) (lf 8265105220901695832128) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 860233) (lf 108860778528776) (lf 860233) (lf 860233)) (node (lf 3539321) (lf 882796791798988838) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 711647910458277904) (lf 1107986671322202160) (lf 1204357)) (node (lf 11745468587) (lf 8264852999531353325596) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 1080981565829988436) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873069) (lf 1153012773199069192) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1006739467) (lf 864777994370547742) (lf 1098986069003206724) (lf 1006739467)) (node (lf 35737416605713) (lf 6641611579735509680158) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309182611) (lf 140754333843470) (lf 16309182611) (lf 16309182611)) (node (lf 7986667575) (lf 882782497342357516) (lf 7986667575) (lf 7986667575))) (node (node (lf 79724123619464) (lf 117660831105078) (lf 79724123619464) (lf 79724123619464)) (node (lf 516157) (lf 864785691555921964) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 1071946881670430756) (lf 1827019) (lf 1827019)) (node (lf 3375389) (lf 127554355527716) (lf 3375389) (lf 3375389))) (node (node (lf 846763051944411276) (lf 711647909585862672) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197744825) (lf 8265042163909842763828) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925283) (lf 138001997496390) (lf 1925283) (lf 1925283)) (node (lf 3375445) (lf 135255768875116) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630585349) (lf 963877532305375248) (lf 17180524592) (lf 4630585349)) (node (lf 90673421238057828838834188) (lf 783712102170083356) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044945627757707400) (lf 1130511267736879112) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080995317913796782) (lf 8560172030501967134728) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95118293049483) (lf 810742501865848876) (lf 9002983994349209714758) (lf 95118293049483)) (node (lf 64324987412517) (lf 864777994169139230) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 11006148635) (lf 65426780905495) (lf 65426780905495)) (node (lf 7047159865) (lf 134149948997646) (lf 7047159865) (lf 7047159865))) (node (node (lf 10182836931262867980292) (lf 1008913531800387648) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564827) (lf 810743594062610478) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 1130531060959739942) (lf 6241820701) (lf 6241820701)) (node (lf 3375401) (lf 13153894448) (lf 3375401) (lf 3375401))) (node (node (lf 303139) (lf 8855211853688846254096) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 1008911876090232886) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1044953871208480856) (lf 16443613413) (lf 16443613413)) (node (lf 3375457) (lf 9002839860469435924516) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221798021) (lf 89620667088924) (lf 7305793459875714990136) (lf 13221798021)) (node (lf 26941189316623) (lf 963856087936057372) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 698139315498287116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507192107241) (lf 1098953083654373384) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 96216999387275) (lf 864786796906020910) (lf 1108019656671526992) (lf 96216999387275)) (node (lf 134702591025317) (lf 8855337962174994251806) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 1269840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014103650366) (lf 17181081620) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14429642899) (lf 5637767235) (lf 14429642899) (lf 14429642899)) (node (lf 499765) (lf 864786791604420654) (lf 499765) (lf 499765)) (node (lf 1827031) (lf 127553751547952) (lf 1827031) (lf 1827031)) (node (lf 3522871) (lf 17181376568) (lf 3522871) (lf 3522871))) (node (node (lf 1026919682161262724) (lf 864770297587744784) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027664485213765386246) (lf 1080987063388209206) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257863) (lf 76974940848136) (lf 15638257863) (lf 15638257863)) (node (lf 3244399) (lf 972868784883105830) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11208417415) (lf 1008895937198424092) (lf 9002983986652628320312) (lf 11208417415)) (node (lf 1071952929991475342) (lf 1008892084881031196) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1071978770662473870) (lf 972862741059141644) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2007157) (lf 90169349013516) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854093) (lf 107214463991860) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407855638) (lf 8264925065921484406828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272265) (lf 2097307) (lf 15101272265) (lf 15101272265)) (node (lf 3449251) (lf 1098960780235505686) (lf 3449251) (lf 3449251))) (node (node (lf 101165137297544) (lf 1080981565829988419) (lf 101165137297544) (lf 101165137297544)) (node (lf 4228309023) (lf 8855446057362144362542) (lf 4228309023) (lf 4228309023)) (node (lf 140752589652184) (lf 1071957876786708536) (lf 140752589652184) (lf 140752589652184)) (node (lf 3260741) (lf 14496235600) (lf 3260741) (lf 3260741))) (node (node (lf 3825524745) (lf 79170474967056) (lf 3825524745) (lf 3825524745)) (node (lf 57729259987013) (lf 963880277192048712) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957033582820) (lf 129751499767816) (lf 131957033582820) (lf 131957033582820)) (node (lf 3391869) (lf 9076689888258703278118) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204359) (lf 783715955024183312) (lf 972885277557686320) (lf 1204359)) (node (lf 8633859947400709554314) (lf 774704901438930972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125765) (lf 698139315229851656) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080994218402152620) (lf 74772159791112) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13624270987) (lf 86866519416862) (lf 8707908145663846449220) (lf 13624270987)) (node (lf 7583834161) (lf 783713201681711134) (lf 7583834161) (lf 7583834161)) (node (lf 48933972254741) (lf 747682760227078164) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577872086) (lf 140746883989516) (lf 16577872086) (lf 16577872086))) (node (node (lf 1543675923) (lf 131952334995510) (lf 1543675923) (lf 1543675923)) (node (lf 516147) (lf 900814488574951468) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 140748495478820) (lf 2056403) (lf 2056403)) (node (lf 3490077) (lf 17181212708) (lf 3490077) (lf 3490077))) (node (node (lf 8117414155484147122316) (lf 711647911599128592) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441922748) (lf 1008905279020564532) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876069) (lf 1130533262130511942) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 135256305746036) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483200005) (lf 1080953530431176720) (lf 1098997064119550000) (lf 2483200005)) (node (lf 130304812884133) (lf 810733698457960476) (lf 130304812884133) (lf 130304812884133)) (node (lf 7181279307) (lf 972862740790706184) (lf 7181279307) (lf 7181279307)) (node (lf 62129856946225) (lf 1153029265873731592) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 95118293049477) (lf 864785690951942188) (lf 9076897071433748742214) (lf 95118293049477)) (node (lf 93089501971846011145191444) (lf 963857187447685150) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038389123694614) (lf 16845684774) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1693418338057388088) (lf 828740400520232974) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 99516339626131) (lf 109956263641155) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056371) (lf 7896017207143898185774) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 1098969578946330662) (lf 15101304989) (lf 15101304989)) (node (lf 3440941) (lf 15838576688) (lf 3440941) (lf 3440941))) (node (node (lf 1351843) (lf 7379481334988652527632) (lf 1351843) (lf 1351843)) (node (lf 97926090784102505085681668) (lf 963880277192015926) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 1130538760896692312) (lf 16443547813) (lf 16443547813)) (node (lf 3490145) (lf 8560262117887677497380) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764803079) (lf 864776894858919964) (lf 891813886658396216) (lf 4764803079)) (node (lf 61026049810447) (lf 864776895462899740) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114897932) (lf 738675560435449868) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507124990184) (lf 9002983960264349253640) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 96217938927759) (lf 107214061273134) (lf 8781695132953935151192) (lf 96217938927759)) (node (lf 9002857885867424759956) (lf 1080950779504328734) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401685) (lf 16846094424) (lf 5973401685) (lf 5973401685)) (node (lf 17248944320) (lf 972858889278455828) (lf 17248944320) (lf 17248944320))) (node (node (lf 118208171532435) (lf 117660831105100) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559221) (lf 900815588623450158) (lf 12953559221) (lf 12953559221)) (node (lf 53332690018385) (lf 138004682096688) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506491) (lf 127556503011396) (lf 3506491) (lf 3506491))) (node (node (lf 95668720124038) (lf 963849490866290704) (lf 95668720124038) (lf 95668720124038)) (node (lf 14430052551) (lf 8265042170506912530496) (lf 14430052551) (lf 14430052551)) (node (lf 16040911015) (lf 7231799291609604079624) (lf 16040911015) (lf 16040911015)) (node (lf 3457393) (lf 140748628820006) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122313) (lf 774708756708950046) (lf 1153049060304551992) (lf 1122313)) (node (lf 35737416622125) (lf 1080949679992766492) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192781) (lf 1062934733606715404) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852433461) (lf 9395896332) (lf 7852433461) (lf 7852433461))) (node (node (lf 44533509398543) (lf 1080962874132037667) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737953558581) (lf 810742496027377708) (lf 35737953558581) (lf 35737953558581)) (node (lf 761883) (lf 90170355744804) (lf 761883) (lf 761883)) (node (lf 3178761) (lf 7305793441184017317910) (lf 3178761) (lf 3178761))) (node (node (lf 118759605043336) (lf 6346382602065745772560) (lf 118759605043336) (lf 118759605043336)) (node (lf 516127) (lf 98961684086836) (lf 516127) (lf 516127)) (node (lf 106994141370981130044981282) (lf 138001863278660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227975) (lf 16375513168) (lf 3227975) (lf 3227975))) (node (node (lf 3288637449) (lf 1080943082922999824) (lf 3288637449) (lf 3288637449)) (node (lf 44535120453641) (lf 1008916274136907848) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957033566408) (lf 6789140484234552836104) (lf 131957033566408) (lf 131957033566408)) (node (lf 3506557) (lf 9002983976757023670310) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335435) (lf 864770297789153296) (lf 108857020432432) (lf 1335435)) (node (lf 59926403964965) (lf 774704903452196892) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125705) (lf 1130493675550572552) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 140746615554056) (lf 1957999) (lf 1957999))) (node (node (lf 42333143932939) (lf 107212987596830) (lf 1153055658179723332) (lf 42333143932939)) (node (lf 3691421747) (lf 810734797969588254) (lf 3691421747) (lf 3691421747)) (node (lf 102762089264516544363790356) (lf 972862741596012564) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913369) (lf 8560172032700990390284) (lf 7986913369) (lf 7986913369))) (node (node (lf 7748434236364146507923) (lf 107215269232704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834534455200006170) (lf 963864884029259820) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9224371956932425629850) (lf 1130504672680280102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473695) (lf 118758396592166) (lf 3473695) (lf 3473695))) (node (node (lf 10551960982613777399830) (lf 6641602564839673528336) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 1080962874132299828) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 138004279394384) (lf 7315693637) (lf 7315693637)) (node (lf 3211609) (lf 7969741127546529169444) (lf 3211609) (lf 3211609)))) (node (node (node (lf 10000343173) (lf 711654507528044572) (lf 1099005860212703280) (lf 10000343173)) (node (lf 1062952877763674276) (lf 810733700471226396) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388921925) (lf 1130533257969762312) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722695761) (lf 8707754990291166740488) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 774704907479523466) (lf 94568939421740) (lf 1098997064119550032) (lf 774704907479523466)) (node (lf 101716973740197) (lf 864777994974527518) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 12349300792) (lf 119311441649815) (lf 119311441649815)) (node (lf 208914994790492) (lf 1153052356020912142) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 99516339626117) (lf 109964249694280) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227824150015983770) (lf 900815587817996334) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 794719) (lf 101165472088112) (lf 794719) (lf 794719)) (node (lf 3457327) (lf 2097200) (lf 3457327) (lf 3457327))) (node (node (lf 1351717) (lf 8855220860888101011472) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 117653516156982) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 1130537662458789992) (lf 7047274567) (lf 7047274567)) (node (lf 3195235) (lf 9003074047650059616292) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4765048839) (lf 85767007789084) (lf 972878680488017976) (lf 4765048839)) (node (lf 91277957880799342247591950) (lf 8855301932278463594524) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14966907023) (lf 85221546786828) (lf 14966907023) (lf 14966907023)) (node (lf 7986913395) (lf 1153049057083326472) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671480971) (lf 1008901984982138926) (lf 9076897081329353392216) (lf 10671480971)) (node (lf 31339772796951) (lf 8265105202209998159902) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287332425) (lf 16846258284) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303352131776) (lf 108861718052886) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 12416376981) (lf 117653516222531) (lf 12416376981) (lf 12416376981)) (node (lf 12685058205) (lf 963865983540887598) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457315920) (lf 17181138992) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408193) (lf 17181474884) (lf 3408193) (lf 3408193))) (node (node (lf 1035923583015338118) (lf 864770298393133072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118210990497927) (lf 1080969471202000960) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 91268592222216) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408249) (lf 8560118003799113007142) (lf 3408249) (lf 3408249)))) (node (node (node (lf 110510650499207) (lf 878297595452440606) (lf 8707755023276515573828) (lf 110510650499207)) (node (lf 3288719377) (lf 6420241643651337650206) (lf 3288719377) (lf 3288719377)) (node (lf 53331750363153) (lf 10403037198) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443654324) (lf 17181016076) (lf 16443654324) (lf 16443654324))) (node (node (lf 44533509398537) (lf 107215269134390) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362543159) (lf 8855247897879028072492) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 1130511269615927332) (lf 680011) (lf 680011)) (node (lf 3162383) (lf 9002983967960930648086) (lf 3162383) (lf 3162383))) (node (node (lf 1302683) (lf 7379400270195359711248) (lf 1302683) (lf 1302683)) (node (lf 105565935485086) (lf 7379562419573154644020) (lf 105565935485086) (lf 105565935485086)) (node (lf 1876163) (lf 1130531062973005892) (lf 1876163) (lf 1876163)) (node (lf 3424585) (lf 134154915053656) (lf 3424585) (lf 3424585))) (node (node (lf 7046733833) (lf 6420178592157042720796) (lf 7046733833) (lf 7046733833)) (node (lf 48933703852101) (lf 8855446071655795523656) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 1153011673687425032) (lf 1941613) (lf 1941613)) (node (lf 3408255) (lf 1153052357631524902) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 702640711203520528) (lf 101160438923312) (lf 77978150488493595035746308)) (node (lf 10920940896786848202760) (lf 711654508132024348) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 57729259970569) (lf 1080981565829988428) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693645) (lf 7969741112153366380552) (lf 7315693645) (lf 7315693645))) (node (node (lf 13490069641) (lf 86865915330590) (lf 1044942872669454404) (lf 13490069641)) (node (lf 4362477613) (lf 774706002426953758) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 1044920335231418382) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 747674509326467084) (lf 974935) (lf 974935))) (node (node (lf 79724190736521) (lf 13086916662) (lf 79724190736521) (lf 79724190736521)) (node (lf 532537) (lf 963864884029079596) (lf 532537) (lf 532537)) (node (lf 2056413) (lf 1130531060825522212) (lf 2056413) (lf 2056413)) (node (lf 3277077) (lf 101166076067876) (lf 3277077) (lf 3277077))) (node (node (lf 10478164998020038606868) (lf 6346391609265000529936) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1441187619047702576) (lf 8855301945472603127860) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892515) (lf 1107993270875504708) (lf 1892515) (lf 1892515)) (node (lf 3178833) (lf 135255500439656) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 79170474893328) (lf 129749620490288) (lf 1089541)) (node (lf 90671650296583557193433100) (lf 783712100693688348) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107668906121) (lf 828747552714588168) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175194287) (lf 1153022668803866632) (lf 16175194287) (lf 16175194287))) (node (node (lf 42334217805837) (lf 1080971123556745246) (lf 1098987168514834502) (lf 42334217805837)) (node (lf 1482805) (lf 7896017198347805163550) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 1130493676490096662) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852597337) (lf 9529851918) (lf 7852597337) (lf 7852597337))) (node (node (lf 29139004465157) (lf 963877535526600768) (lf 29139004465157) (lf 29139004465157)) (node (lf 2056381) (lf 1080958476085788716) (lf 2056381) (lf 2056381)) (node (lf 6510321693) (lf 972868789379727398) (lf 6510321693) (lf 6510321693)) (node (lf 3211559) (lf 135251071254566) (lf 3211559) (lf 3211559))) (node (node (lf 999903581552459926) (lf 774698306382430224) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663171) (lf 105558217064502) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 138005084799056) (lf 16443580645) (lf 16443580645)) (node (lf 3490139) (lf 972867685371478052) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221601413) (lf 878297595318222876) (lf 1108019656671526960) (lf 13221601413)) (node (lf 1433647) (lf 900805692213346332) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 140747891343368) (lf 59928820162573) (lf 59928820162573)) (node (lf 13577312605488510795824) (lf 1044909887320621064) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 25840603750407) (lf 810743601377476654) (lf 1071986461069115472) (lf 25840603750407)) (node (lf 103916265447573) (lf 900806791993557022) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 13288128539) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640652382) (lf 118757188632596) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10256777031044682629126) (lf 1080973869248479299) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 532541) (lf 1080959575597170734) (lf 532541) (lf 532541)) (node (lf 15101321431) (lf 10402529328) (lf 15101321431) (lf 15101321431)) (node (lf 3424567) (lf 127555697705016) (lf 3424567) (lf 3424567))) (node (node (lf 810742502000967812) (lf 810727103401459728) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125357547602052) (lf 131948912214070) (lf 125357547602052) (lf 125357547602052)) (node (lf 6912794663) (lf 140754334679156) (lf 6912794663) (lf 6912794663)) (node (lf 3195245) (lf 828753594659766310) (lf 3195245) (lf 3195245)))) (node (node (node (lf 10134610055) (lf 963856087935901724) (lf 1107986671322398776) (lf 10134610055)) (node (lf 131403384938639) (lf 8855337961075482624028) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855441318030) (lf 891797947766325260) (lf 130855441318030) (lf 130855441318030)) (node (lf 16577880243) (lf 7231790286609372577804) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745353871) (lf 900818886352863267) (lf 1153056760107286632) (lf 11745353871)) (node (lf 65424633159703) (lf 7084333445201925619756) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509769) (lf 16510050422) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260675) (lf 9076545764274534137878) (lf 3260675) (lf 3260675))) (node (node (lf 14563844233) (lf 131948912214083) (lf 14563844233) (lf 14563844233)) (node (lf 4362592287) (lf 1080959575597416494) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942040) (lf 138001057972280) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178821) (lf 134153707094086) (lf 3178821) (lf 3178821))) (node (node (lf 3825606695) (lf 900799095949033488) (lf 3825606695) (lf 3825606695)) (node (lf 1646665) (lf 8855401031261475225664) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 9127460872) (lf 132506789404873) (lf 132506789404873)) (node (lf 3187075) (lf 8560172046994641551398) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 878288798419763216) (lf 140749836845104) (lf 1335429)) (node (lf 11611234443) (lf 8855148809891132719132) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 1080987063388209236) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057823917) (lf 828737101985349640) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9597722763) (lf 878307491057238046) (lf 1107993268392165444) (lf 9597722763)) (node (lf 62126769446957) (lf 783713200205316126) (lf 62126769446957) (lf 62126769446957)) (node (lf 1089988771729391762) (lf 9932333076) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986667575) (lf 76971183046668) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731948684) (lf 123151745204259) (lf 9731948684) (lf 9731948684)) (node (lf 499763) (lf 864785692092792876) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 1130534359360454692) (lf 2056415) (lf 2056415)) (node (lf 3391773) (lf 129753378816036) (lf 3391773) (lf 3391773))) (node (node (lf 990878240020267148) (lf 7084261372214724771856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197728441) (lf 8855337974269622157364) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990851) (lf 1130522267014070342) (lf 1990851) (lf 1990851)) (node (lf 3391829) (lf 17181802604) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409392645) (lf 1008885487810928656) (lf 1044953867785797680) (lf 1409392645)) (node (lf 95119232770189) (lf 783712102706954268) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262138234951729288) (lf 1130512367248523272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1974385) (lf 8707745983091911983112) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720901) (lf 94568939175980) (lf 8707908146763358076998) (lf 86321394720901)) (node (lf 31339638464533) (lf 900806791724974110) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 11007123492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693418338862825560) (lf 135249460641806) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10182981059645083369476) (lf 1080969474624847936) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056383) (lf 7084360467899201519662) (lf 2056383) (lf 2056383)) (node (lf 761933) (lf 1062940781927301158) (lf 761933) (lf 761933)) (node (lf 3457321) (lf 655408) (lf 3457321) (lf 3457321))) (node (node (lf 319523) (lf 6641611572038928285712) (lf 319523) (lf 319523)) (node (lf 55531042086981) (lf 1080969471201902646) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 1130531064315183192) (lf 15906676933) (lf 15906676933)) (node (lf 3408225) (lf 1153022670682914852) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1105927) (lf 85766403702812) (lf 882806687403638840) (lf 1105927)) (node (lf 61026184060967) (lf 1008892084880850972) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827885064449117683724) (lf 1130484879725854732) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 141303419363565) (lf 1107960283043332104) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9731956875) (lf 864786790463569966) (lf 140753863868496) (lf 9731956875)) (node (lf 134702322458773) (lf 86867056361502) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 2056272) (lf 1777753) (lf 1777753)) (node (lf 1720439936224313406) (lf 7969741118750436147220) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10671546503) (lf 13086916684) (lf 10671546503) (lf 10671546503)) (node (lf 4094009373) (lf 7896071250339426730030) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 138004279394352) (lf 14967038111) (lf 14967038111)) (node (lf 3359035) (lf 108864805060676) (lf 3359035) (lf 3359035))) (node (node (lf 1368103) (lf 900799095143579664) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 900825483691229248) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257831) (lf 630578717843881992) (lf 15638257831) (lf 15638257831)) (node (lf 3285391) (lf 1044926379994775590) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 1008892084880957468) (lf 9076770962947600744504) (lf 13355901063)) (node (lf 1071961176664260750) (lf 1080949679992700956) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395977) (lf 1130522263121756172) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679253) (lf 91268860657676) (lf 7852679253) (lf 7852679253))) (node (node (lf 44531361898509) (lf 963869287243235380) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104703966975552176150) (lf 8855220876281263800364) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159866687688) (lf 2097403) (lf 123159866687688) (lf 123159866687688)) (node (lf 3482023) (lf 140747555078166) (lf 3482023) (lf 3482023))) (node (node (lf 118757323341960) (lf 1080981571400237142) (lf 118757323341960) (lf 118757323341960)) (node (lf 516151) (lf 864790088797044788) (lf 516151) (lf 516151)) (node (lf 843877) (lf 891820488761327684) (lf 843877) (lf 843877)) (node (lf 3293509) (lf 15570108496) (lf 3293509) (lf 3293509))) (node (node (lf 7046897703) (lf 1080943082922934288) (lf 7046897703) (lf 7046897703)) (node (lf 40136939708425) (lf 1008916274136842312) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461640) (lf 134149546344456) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3416479) (lf 1044926379995037734) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 878297594512916496) (lf 1044942872669356080) (lf 1335431)) (node (lf 1417261) (lf 7084324429206577840156) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 10402988040) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957302050988) (lf 972852292208689160) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 7453250302387237781643) (lf 107212987531294) (lf 9003056050843736145988) (lf 7453250302387237781643)) (node (lf 7583703057) (lf 783713202218582046) (lf 7583703057) (lf 7583703057)) (node (lf 64327403610133) (lf 1130494775867523092) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805928259798) (lf 828739302619283468) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10134659219) (lf 900825483422752832) (lf 10134659219) (lf 10134659219)) (node (lf 516139) (lf 900814489111822380) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 91269867372582) (lf 1728667) (lf 1728667)) (node (lf 3522845) (lf 11140464678) (lf 3522845) (lf 3522845))) (node (node (lf 1302559) (lf 8264852992934283558928) (lf 1302559) (lf 1302559)) (node (lf 140750441922744) (lf 1080962874132234292) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315726437) (lf 140754334302278) (lf 7315726437) (lf 7315726437)) (node (lf 3408215) (lf 17181868148) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630683653) (lf 1080943082922860560) (lf 1108004263508508720) (lf 4630683653)) (node (lf 130303739076749) (lf 7084360458003596869660) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996939) (lf 1130522262853320712) (lf 5167996939) (lf 5167996939)) (node (lf 62129856913489) (lf 891787498379329544) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6346382602072256233604) (lf 900827139401121836) (lf 1153055658313941062) (lf 6346382602072256233604)) (node (lf 93091568025198314593337380) (lf 1008893184392478750) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748167) (lf 393243) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693417238545760312) (lf 1044913185855242254) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10537312389) (lf 109964249628744) (lf 10537312389) (lf 10537312389)) (node (lf 1400987) (lf 8264952088618760306734) (lf 1400987) (lf 1400987)) (node (lf 15034196124) (lf 1130537658029604902) (lf 15034196124) (lf 15034196124)) (node (lf 3457325) (lf 15972810800) (lf 3457325) (lf 3457325))) (node (node (lf 1368227) (lf 783705505100316688) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 1008916274136809526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1130533264412213352) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 9002983975657512042532) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543626759) (lf 900805692213452828) (lf 7969885253729721565240) (lf 1543626759)) (node (lf 61026049777679) (lf 864776895999770652) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681671) (lf 1130493675819008012) (lf 16040681671) (lf 16040681671)) (node (lf 140753663541484) (lf 8707908112678497615880) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10671497359) (lf 107214061338670) (lf 9003056061838852423768) (lf 10671497359)) (node (lf 9002839869819446395028) (lf 963857187447930910) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 15570526312) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248813248) (lf 1098959680723877908) (lf 17248813248) (lf 17248813248))) (node (node (lf 118208171532423) (lf 123151745384515) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 7896107279136445759534) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 134150821412912) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522875) (lf 129755526299716) (lf 3522875) (lf 3522875))) (node (node (lf 126455515504802) (lf 1008885487811084304) (lf 126455515504802) (lf 126455515504802)) (node (lf 15503794375) (lf 105558754033728) (lf 15503794375) (lf 15503794375)) (node (lf 16577781959) (lf 7305586267904576503816) (lf 16577781959) (lf 16577781959)) (node (lf 3482023) (lf 7231952430489609371686) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899086345) (lf 774706001822973982) (lf 9076897063737167347768) (lf 4899086345)) (node (lf 26941189365777) (lf 8265105201110486532124) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750395921) (lf 1098963530625744908) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852433461) (lf 129751768203276) (lf 7852433461) (lf 7852433461))) (node (node (lf 26939175837705) (lf 1080962877555081268) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825655861) (lf 810742496564248620) (lf 3825655861) (lf 3825655861)) (node (lf 778323) (lf 137999715532836) (lf 778323) (lf 778323)) (node (lf 3211529) (lf 882787995705966614) (lf 3211529) (lf 3211529))) (node (node (lf 237595) (lf 6641530507245635469328) (lf 237595) (lf 237595)) (node (lf 12953575599) (lf 963869282075590708) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 972885282054144068) (lf 1892581) (lf 1892581)) (node (lf 3293511) (lf 16509747280) (lf 3293511) (lf 3293511))) (node (node (lf 7046832165) (lf 8265105194513416765456) (lf 7046832165) (lf 7046832165)) (node (lf 57730333745223) (lf 1080973869248577608) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 7231862342004387381256) (lf 7449976939) (lf 7449976939)) (node (lf 3539325) (lf 8707908129171172032550) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597579) (lf 900799095143686160) (lf 972886377069330480) (lf 1597579)) (node (lf 26941055082509) (lf 7895981168451274506268) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 747682759421771784) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584210991) (lf 7231952413996934955016) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 963857187447791646) (lf 972886377069412422) (lf 24740957921293)) (node (lf 12148170899) (lf 7084360459103108497438) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 1044920335634071572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913337) (lf 1062926485121794060) (lf 7986913337) (lf 7986913337))) (node (node (lf 1220629) (lf 105564055699520) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 1008900880974053420) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 882796796832153638) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 127554489745446) (lf 3490079) (lf 3490079))) (node (node (lf 10551960982613777399822) (lf 774698304369164304) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 8265105214304626065460) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 129752774836304) (lf 7315693605) (lf 7315693605)) (node (lf 3359067) (lf 8781397866791225835556) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074084997) (lf 878288799225069596) (lf 140753058463792) (lf 11074084997)) (node (lf 1062944631225090188) (lf 7896017197248293535772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551710789) (lf 1071941932593037320) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722695729) (lf 9002902895471056437256) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 774704907278172292) (lf 963864889196724268) (lf 1062977062656868432) (lf 774704907278172292)) (node (lf 101716973740181) (lf 864777995511398430) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 16845832248) (lf 135804116164807) (lf 135804116164807)) (node (lf 208914994790460) (lf 675621311187435540) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 810733704834072708) (lf 963880277192015939) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548349) (lf 95662612332590) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 138001057775664) (lf 6510338079) (lf 6510338079)) (node (lf 3375413) (lf 107764488110136) (lf 3375413) (lf 3375413))) (node (node (lf 3557138469) (lf 810727101388193808) (lf 3557138469) (lf 3557138469)) (node (lf 125357748953282) (lf 123151745384502) (lf 125357748953282) (lf 125357748953282)) (node (lf 7986864231) (lf 1130538761970434152) (lf 7986864231) (lf 7986864231)) (node (lf 3228003) (lf 1153051257985663012) (lf 3228003) (lf 3228003)))) (node (node (node (lf 9597689991) (lf 107212853313564) (lf 1044936275599687736) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 900805692481929244) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040648847) (lf 137998104920076) (lf 16040648847) (lf 16040648847)) (node (lf 16577896691) (lf 1153056753664835592) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 1008901980485607470) (lf 1153055659521900632) (lf 11745222795)) (node (lf 31339772698647) (lf 8855401012569777553438) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288981) (lf 15973179502) (lf 6510288981) (lf 6510288981)) (node (lf 3187075) (lf 10066984982) (lf 3187075) (lf 3187075))) (node (node (lf 12416376969) (lf 117660831105108) (lf 12416376969) (lf 12416376969)) (node (lf 12684992669) (lf 1008901980485681198) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401323098192) (lf 17181925424) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3473729) (lf 13288210502) (lf 3473729) (lf 3473729))) (node (node (lf 3288653861) (lf 864770298930003984) (lf 3288653861) (lf 3288653861)) (node (lf 15503909063) (lf 963875879145603136) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 9127198728) (lf 1908841) (lf 1908841)) (node (lf 3424633) (lf 9002839861568947552294) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13490004103) (lf 810737553727979550) (lf 9002902928456405270596) (lf 13490004103)) (node (lf 7583703087) (lf 6641602572536254922782) (lf 7583703087) (lf 7583703087)) (node (lf 62127843385361) (lf 1130494775464869902) (lf 62127843385361) (lf 62127843385361)) (node (lf 134706416615604) (lf 738667307924226060) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10035244958226898321416) (lf 109955995058211) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 466999) (lf 864785690750533676) (lf 466999) (lf 466999)) (node (lf 12765570287955020955674) (lf 891802896575283236) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3211535) (lf 9076897045045469675542) (lf 3211535) (lf 3211535))) (node (node (lf 1269907) (lf 702640711807500304) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 864790089602433076) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1062957274601717828) (lf 1876131) (lf 1876131)) (node (lf 3375437) (lf 135254426697816) (lf 3375437) (lf 3375437))) (node (node (lf 3825606665) (lf 6641539521041959993372) (lf 3825606665) (lf 3825606665)) (node (lf 57729796874309) (lf 117653516222540) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742797) (lf 6789149491433807593480) (lf 7315742797) (lf 7315742797)) (node (lf 3441023) (lf 9076897053841562697766) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p30507 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18423e3c11502911c2e037870a88bb117428e446b8fd21f1a233c4670a1a11aa37ec7e70df91f363ec87cca42b088c2ce844924291d3e3fd874f0639482e2e6920aa4470d6c16c52218b4a17e43268614a43f0ac424c812e8adf15bc1e743cd873a0f328b2c1b722c9487628084c2878b0e8c1e2521b879e486606487010ee9485e2e585eca41b144c28684c2858f173c212920c857f0b1c15f833ca42b17dc305470b8b9a0e9420d870aa42716142c38024a41716a490552118b820f3a3dec7e90f7a15d2907c5cd082e48362d485f0a417105c2f552098132044a903c0d902214816387871a8ff3117c08847698ff21da2901c5cf230948062e891410b1218b28d7c5890cf1132e1d28419235d1326264850b099547fe24a83b8a3fb033c08751fb8b6646c28fcc5d700ca0f928fbc03b020e47623e7c5a70be11c063ec87008e1712f41f242db8f9e1c2a16bc2db06420b5a8fac1790a7a0dd436590f9033947ce2a683d5098547c62a38564a2cb01c48b251ef8a9215a28f6d1ed23de3c340fc8f46a3df07f41028f06a3db37ac6f081fb1bb51a067cb8f1505663b3233ec1b5008a071a30dc3670a7e464a30bc6810af619f22bcc61b0af2185a8f5c52f0146465c304822b0fe61cde3eb8736a3d311ac231809501d1479e04780b6a3cb037401251e38aee47862bc862ca3bf143c23251dd8cbe45028edc08f01d1476604780ba8d33197c33f46958d2a160c34c5029a04e40a43189024a2fb0e8c8be41dd836e17640ee51d786ee45c22b6c5010ad947562a485650adb141423143c787460f1a2b5c56d0a0215aa8e9c53523351d5e402831d0eca1d5a176c2ed23a31ffc3a3c7e10e8d473e1d185b3078d473611e8245041e02e20d4c37b0351064e0bd8192a397152c2b251c9811e02e28e3c1b9041e00928e2c3770721470e0698110a383005c2c950778b8e0f3e1ce83ce877f0e8c1df506fa0ee1aa4353906ea0ef41dc35690dc87a30e7402e83d0a37f0e8c02083c6a0d71a7c34e906aa37b06dc2ea8592a377017c04951b98ce619c44e347f98fd21bda3b8c7710fce1bd23c6c7f90ff61e32705c1eb0406382a8dbcd590d36356a8dac20d04d1328e0948671194546ce24d87f10f231f843c851b18746108c8d7c041078919962c986b90cca14728d6c5c90bd9198e33186788e4b06b439281c08fdb0d941c146eb8fda1bac3d78558a3570d141c247df8fe21acc376c6ed0fbd46a61a386bea34f149435e43b787360eda1e5c39d079546963f38770a347468c8d28f1f03be3c328d2c1f703d63c0a8d1cf051e66079478b51a18b9217aa330c6790d7219828cfcce719a61a8466b519d873616641ff83b6a33715242b246618cc21472049c20d012603a2730ce6101f603b47544e619cc203d473a40c182a2153c0d540bd817a002c0605193a32615628c0c3652301466634386c6a32f0d4430486c2a32b156c8c9c38708ab1ed43db8760834f05f40d3444f889e13cc22a51918a4213742ab51038a5e1804881518f82ee156424b8186873306d401f85b5059a07321cbc399063e0e5a371c04b07811b8600386e30dc146362ad918b8d9a462687b87aca30f16a41df5185836e076a8c1c0f91e5d46061a38386a2ff0e8c0da804d004945f62d783c68e0b1fa438247cb8fce1f2a1e1c5b7009a0f0a3b7c7ab0edd1c8e3f48722a2e712ec34b40978302025a379c7210ab61bcc3dc4719a2e61c628bdc61d04dd45e62ec81daa2ef06dc0ee46f18a6a1bc28bac0e704dd45ce3fd87aca2e30834137516fa2c2156a0d4c55102fa039c0d4516d836e176c0ee516b86b20e528adc17b22b51db63b687078f9e1c1a8b4c65f0cf1459e3f48768a2cb176c0ed47958ff61e528b1c70f0f5d1cce3f78732a2c343fc3d7515f8f2a1fec3f5479b8f6e1e6a8aec6ed0f31456e1ac81928e4b1dbc3d58724a2b30d5c899479d8ed21fa43ce515786d20dcc5a451558ce60d3436051538fa2191a8a8c7430fc21fc239fc7f90ff61cfa8a7c20d04d545362e585eaa2971a247ca51498aee1a4a2fac5f50d4e1aa47a245f59e8e1aac7bd45f38be615dc2fa51479e923df43568f84a28b0e2c3fa5143813217f489951418ba21a4a89fc7ed0c061bac3e9864a8fa31fe43fd87d08fab0dd455746ef8dde1f5288ec34f223944f687b87eaa2771ff489cd0ff225944de1ab8390a25b0d2c89650f3861243ca89ac1b903760cf2899c20d048144c634f869d1e8944be34e869b1ef544b629986730d8144ae1b1910ca25344541c251278eba1c3e3f7870ea24b44541c147418fde1d02891c3a707521472890c4d5090e127a88fc48709654406880864aa23b14cc30186c2a23708341ad833ca23305dc2998186a22f0c0c33983830d7e445687f875ca2270d7409c8190a2230d6c120510f83a23c5a886c29d05d9442e29986c08f7720141c187638de61d8a36fc6df0f7615d239ec7d70e79442612f87d10e731fec39c5107822e0092882c17d0351440e32386c322031f4c87fc7ef0fd943f63ad90fb8ff61c6287cc8030e3f1edc38f50f78ff61fe287ac099048143ce1aa8390a1e30d6c11e50ef8ff21fec3ad46f186be064a1c5c6f10e2906460bd819087130e2c1868388a1db05dc2938345030d157e0bc853f06ce06722aec55f09e215722fdc5fb066e1472875c43908c5) (ReplayFast.packedGroup 6 0x15aa9a3c43d09354d163a987f4a68744943605341853a0ae633b82b8a67f1514966533d87064cee88a86c2a6731d6422546f18a6a1bc40c88043015a04c40125337839e0baa15cc34d05714cd62ea81d6a66701a413753318d121b2c96d86b0a6570d7c995532f8c4e09aa3c9c7170f254cb634386caa65714d495d532989be2982992c0b326494c9e3f59154a64b0634120823b026e4c82991c23b264316c40e642b985721d0c98fc7f10d814c762f182970c95440688086bca6370d4c29985fd0d854c6609c82d4a2a711e48a9531786ae4b4a98ac6750d654c4e33682d4a6230744175530f81660632986c29d0d12074417587470ffe4b325dac68917694c2e3fe90ff221619c45fb53098a06466a983c4e923354c160348024a607187c3c0530189d24bfe1f0815309914bf6338867317151d2639e8748a5ef14d497b52fb8fea1e142ab52f98a5645528a9c6010f03454c36644518f02114297bc6d123dd0c7614e81d1063a1cf412d52f586e60dd454952c986f64b22979c4d90ab94bc61ba86cb25df43e40cf52eda1ee1b2a975c7fd25d343fc8aa52e789ee126a972c2d9066208f2971c52b0ce21b02970c67122154b7e89e86c0a5bb1acc96dc6ed0ffd4b6689e92cca5af1d4c40152d58f22126a969c37707294b4629a925ea59f1a3c36552cd86de1a2436552c5853a1d3a3d0c7a108951136962844ca5970d2429480a70252062a964c0d522554b1e89e86caa58b1e0c38952c38f36200a3acc7590fe94b063f892bf8dda1ada95ec7f30f06114295dc0b30325084611d82110c214ae602481c6a56f14d48ad52b58a6a064a959c5ab256300fc0e5524d883e4932883c067220d046608c82a4877312641dc47e180d21f82957c04503954a9602492a4a55b00240e652ab80da4612167c0490b6a0b3c0e652a9808e0f02953c5b7009a0f1a10ac215067912e625c84b70a391e863c187a088bb116422e52a58b564a8e16581cca543168c1db52458b46491294fc5cd082e1f3a3b8c5cd083617c207cc5c100aa00a407c83cf0ee201e294ec5b503994a6e28084c6a5330d6c89952978b56107c94ac5cd0be14a4e0a6811ca523018c901528f8b56072a946c5a909954a2e01f823ea51316dc0e6528786ae0e441958240a50b16dc0e55283807e071a940c065083e022293fc041084a022293ec5530db5499e01b92668fc3099c3f0527b891a199c08e5279806611142b752198ab21d443d7456f890a1e243c39167234a15ba908c0592422094490c52778a16144c23452758a22146c23252738792119a938c5810c2149be90a844524ad49b61bc8394a4d717242d2864d0bd927c626c84df13e14676221919ca4d3467492bd2570909499e24a83b4a4cb16942f65215806648521dcc5a107711b9637280c8a4c7172c2f852618c4e45da92fc359032149761bc81a2a4b70a7c08e525989322faa372c7010dc9495e3c5876aa4ab152c0d25253811a1b82928cf031e0e07bc786524f80820f02926c0650fad492e02092429a0333fc680851ca4930bfc1828a9ca48f15440d25245888a0eda2b7c56f076d490e2d483c4a483174c1f24fb98c8618ec7dc5215888a46728ffc50b0a2611928f5c43b004946668a385f2a31f02a401251478da20e5a895c54b220941ae29a818e8ff719442f947efa336152491b47e18baa45da383c707000d1f662ed83e48faf17341f24755a33615243aa47c38a4e463a3e0c5d90d251efe1a891ea8bf71aec2fd45f58bea451a3dbc63524291ed634d906a8f5715048cc418782ee061a0ccc1790331067e0bc819e838306b40e0418982ee06220c5c177031506160bb818487670e6c1d943b587360ed21ddc39b07751ea617a912a834305e40d0419d82f206720cdc1790335074e0d781d287a70e741e94765880647fa3a6c7650e991c863b287208e2f1d9438b47538f6e1d4a3c2c7b70f691d663db87848df71d6437d46e98f561ba23bbc7ab0eed1e0e3eb87828e5f1f5c39747038fae1c0a3bec7e10ef91d0e3f087428ea31fbc3a846e78fde1b9a3c0c7ef0f011e7e3fd879e8e8b1fec3a2478b8fb21e2a2bac7c30ae91e9e3e085748f4b1efc2ba44ff8f5213fa3d1c7a309fd1e863d284fe8f3f1e7c27f47538f4e13fa3a8c7a109fd0c763a9831c8dcf1d4418e40078dce001a372c6e5000d1ba63748006a4230164908523f8a6a472a8fcc3a523f141de02e9076818305f406046e387461b8a89bc377226d461e1d191868de305ec378411d82fe0472335c6b90cd508560dc821483af06dc0eb418d82f606320c7c17b031d06560bd8194839b06d40e641c9836a07220e5c1b5039507560db81d487830e8c1e043e5874a0f92152c1bb0549123e1d4848e838f06d40e341a582fa06920d5c17d0355068e0be81a2a2170d4c885523d80da45e291dc06d240548e6038916c87870e8c1e141d9804a16140ec42458296009211fc23f0646091291bc50508d147fe01b91fea46b10741d284bb23f148ce28087558a0a119238ac715063a1edc3aa41db80c606dc2ea81daa463018c8bc472b8eb21caa90ec503243948be2e88690a31b14f48c6522d8a261332915c1b70bb2075a8bcc1b722f11e3e3f7878ea3ff0e6c2cc91fea453046c28e43b987360ee2913c5ad22d1489606f80248fd312bc3ccc4ff0f321f843d147e78bf2)) (q (ReplayFast.packedGroup 6 0xfc11184490b72324c64d86411642077c64a85d524c116e601f85b90106109c4d28d7f01da03ec3f08c848b7316e401f8d7f0fc2020473089a48b7300fc01e85b90b921f3a2dcc17b14360c9419982d90b722bd24d4cc13008200fc01e8c7518aa07dc63885c913524f6c62684270f9d31366268c6318da125458d49a9989a31546318325066631da0e4cc51039203dc1118075064a0cdc12089a918c3044c4d249a9888e080c6cd45fb82f6286c2dcc129163507262dc80751b3e088c6978325066e09040bf818122fe01242d581ff0bf607240f48d1f192a34d42248499163517ee0f48d1a8b7303e42e4918481f334bc0078011064a0cdc120851b0a220cb428483330a2e17ec678826b0b7207d410181ff18c203e46868db9135235b2630c3330a2e31546388c61135316ac2e79179135103e6284851b1a5e144428b85fb066e0cb4678826b0b7207d410180f904de0c9412080f727b6088c06c89a498371f243b783b69353164c0e4866a81f3003c00883330a2e013462a8d050b9e16a48bc85930cd61f3c94f83e719fe03e478445b9866e0cb4678826b0a12144428d85170bf634bc0078011066616e44d483ab183607dc61c85cf0b5245e42c9866b253e118a4d4c5b91826088c192833704820cb4678826f1856112406c93dd134916e619b832d19e209bc06c8d2f007e31d40208325066e09041968cf104d6337c0bd85110a2e16e460d8c6303ee07cc6bd8d61246248ec0b58d87195235dc26384ab143e2c7405089a88b730cdc1968cf11a5e00fc63a804104d6091c31a93db0b7131de63b82d909320acc57b45b98b3a17dc30587c50f9618842dc9184a7bb304c07d8c3098374f74026804118354f76615803f19f5342607e80f718d133c66848caf19e234246cf81f503ee45dc2e78c389aa314fc9de4cf198a234bc19283370482342466f8c75008218d49ee8cfb08922ba4590824f1aa233c29eec04103ee077c9ee84491af64f5c68f53dd95d209f404089a49a13342466f53d78b9e45da684c18102fe45fc697803f004e0c9419b82411a12304c0f48c5922ee173c1018c709a1318d41118d09089216743db8ae916421f24127876f076e354460f84011a4535468bb85cf0ca9342661581e91a3e45dc2e782031af507660db81d898eb34249eb8c749a13087c1118d089a5f0c9419b82411a5e354462e93e119ea08949ee84471a8d4f86192833704824f660bf818127c134be6978325066e09049ec93e318b2077c0f58c55251e31c29f1c17f0302088c9ee93db088e45fc69181df1e114f860e581b50afa00929efc36707094f760bf8181117222ec01253dba7b6111c2218c62a7b731a42248d729b3f367c0ef81f5183d367e67881e9183535fe6bf81f703d633c26bfcd0503be34aa697c325066e09049ec817f030234bc6bf8025036a077c6844d7f864a0cdc1208c75074635fc9ed8d9f1a114f6e2be81caa7b305fc0c081b7004a15f49ec8c7527b6072c68453db874635fc6cfc21f117611146cf53d9a7b20e8c11088bb27b6318c2218c68a7b70e8c9ed53d98afa0e8c9ec822311764f6e22484471ae54f660e58c54915705fc0c088ab115200929ebc22118a9072616681c8a7ab029c0c4415782aa055c01253d38a7a05dc2938750a7a3084c13753cf8a7a4d4c8c48558a79b160c2bb867ea797153c0a881a4a793153c0a881a6a78f149c9db53c58a4e4edc8b18558a787149c9db93c1a2c6156a9dfc5e707b610a2286c5130a1a131a9dec19f27771c642ac53b9a1ee43ec1ba938b033e1874061846ca45b1534916846ca76f0d3c04f81889c430fa42008e20a76b15dc2c093b38c3219528a8c75d070513f609c82d6893b140428293608577454415d443d89fa10f424e42718a9a0f84236426d84e20cac136538386ba4e0a8cbc52325f6465a0d0c0c303414ec627491d2a62b054c0b952db8d964b6c1819314a75f1d8c27f53ad8d0e4d7a3cbc797275743fc97053a98a6a444a9b7c67306a2180c35f87f10fe61d0c39b936ea6c743bc36551178ce618249b391170fd61fc43a7874326c54e9e06187eea74b1b442b553a38c3a073c1bb826aa74314948aa539f841609dc3df539d82624e6e245811ca73300f404453978e721cc29cac6ed0d614e4e03481d4a723082c0e8825aa71f4594233535da6ba1fc29c6c61f27170dd42a286cca713178c145903ea70f0d240df830505754e1621d8096a70704e40c646458a66180c32286c2a703047c989537f86ee43ca9bec52f0d851d5e344829d0eae1b2a08cc667023145ee061917aa6f71d3c3988228a6f33eac82085b103914dde39e937583a209629b9d151056d4dc629a91eea6df0a2c0df822906360ada549c68915264bd49b6c61f0d914dae14e82f9056d191610587eb0fe61ce439b86ef04b608a40f28644a6d3148426f8556a6cf182429786c4a6cb14bc8cb53638636086415b53618c4e0364234535f890e1354259535d8f22127a9a5c43b26951836307860d0b254cb62a0932ca6b71a1c9acc3690d951f4e06c82688f031fdc97044518f02191c27c84510fa54d5e30f9102a6ab43dc9a9c53d25994d461af80b3031a04c409b807b238e4c923c6c48709aa1a1c24f878d0d954b1e2a183750d0e4b1c970534d81624d329a7c61f0d994d360558024a697033c04b53498daa) (ReplayFast.packedGroup 6 0x334c1f58cc88a231da46c583ed1ae5142600c91c087b306d40228024825f16bc02383c680ab45bc361405399b600a61ec8c31025e304c499802700e20f646188c131266009c09780691862146c288846d0bf20f641998517025e175428492ab00a6080c0fa8d91190e32ac682839d00aa03c42d88933004e31c400c8009005202348de81cd05960b3464f866b022a48ac12380c90dfe1c0437087750df215cc62880791af60ed61f383c280a70f641da8d431a9a014c0fe85bd19ea0f3c49987790106317437d802900f114262848205040634f2284ccf11a990f6628d85110e52311c2fd8933004e169428485f1254e0f642154c478b4a146c288926b0be2106c2314933808a24ca2fdc5091846173c2fd8c69188d17ee2848c230bf6173c68a8c698b4a30d22fdc5cf0b4a07d42fd4c67866e0cb4915933322f1308e6cf8d1719ea078c6114c179826305a618c509182d304e65781fd19ad2e266338d9a926716c411b81ca8a132e246598063126632e4013850918612e264998cbd03ce32e2499c16b18d22e248bc919f02d614440af851722f2131c28d924d12652e260af816b0a22145c5c481c90b4a107c609924c97132e240e44c6980be018c03281c90a22146c6344509846e1422634d26b08d9319e6418d9098c7002401d802698ab0cdc192817b030202e405e8045047931461f783ce9873030c23247778a8a067a383c53306a61b0a2dcd0fd07090ed66a683fb1a85072665c8cd703d632ca097c12f1a2e080c695412f83d207c46a640f98e0e04ba041c0271972314407680f718fa017c60b40278106009c0e480f924d6366a07cc3b50eee072465c80f9040235948bc83991b521a6c6d240f9839203e465c41c9876a1ddc0db8c91039230e42dc876987e60ffc6b745b9987207243bb80270baa45dc1238cb918a203ec30e83b5036e32440e785b91ade1da42de8059193916e60c0817f0eee06dc2dc80251972009c3f08c5101f6111408788248b7332e40e4864301061ddc1da81b71922009c9358c5101f649bc2dc4c3fa4ae485261cccb903921ddc1da81b702fe06041d28025007e07dc65745b9807e318a0e4c0830eee0ed40db8c91004e49ac3f08cb918a20cdc0bf8325030235ec222803324ea0e94012803f007a08ec6828c9f043e168c0e485b9162a0ff46d64027987e0ed43bb81b7197205fc0c080271b3631b41d28025007e03e60fb8f08804f0ed43bb81b70a3605fc2888181004e00fc61c402799720ed43bb8c3f004e06dc6488337064a0cb411d8c6d22da09bc62a8c6301b203e2631cd7b03ee33ea61cc0250ee30e942314027842e14240138c628a1300fc9ec4027836e324461c802707fe31c410f8d04804f06dc6488c3902fe06043b88509074a00940138c5501f6087c2228d051f7249a262acc5503ee31c261fc51b076a1ddc04185110b4a173c61f846298c731a410f8f08987330e46314c358ca617b2618ccaf03e632f23bbc3b51972020c6188c3518da35fc2d28777187f107c2f84c35990a32e46188c35187e3252284c51b0a22142428b8c67043e340264ac51b0a22142428b845f1a0207dc6c84c9182fe06041d180410049321665c8337064a30c411d80830a3614446bf922108d1320e1f48d7a98b327944be80a7134530fe0418325066e30c411d9220986b0c9419b8c310476020c61a8cb89873087c67d4c358792146c2888463244235fa618cccd030205fc0da83b5007e00946188cb918a206040bf81b5007e00948bf8cc3088a0fa449b8cb303d6079c66b8cbd084e4a946698c91092a253a618c3a519911dc61e48c6c876b020c65c8c850ee22e241da4c2b8c9a1842613c5a50c9a46823b4cd830ed2320a5c4c51b0a2224ce93584628ed31f8468f43b582fe05ec0c08c711872366c6c880291a120fd41ce8055184e1da410f8d05036a45fc2168d7b14be24cc49b809b004a012464f83b50dee01e21dad1670dc2048c1da476998e230e46cd8d911a12309c02a83f5005205fc0bd818103ea34140da917f085a35ec52f8b15126e009402481c3193e2e2409480790ed20ed2613c17f030211146bd917f03ea34123b8d1650ee1307e11d8578982b15149784c13a4c6131a3b8cc59183e30c46098cff0106169465c833702fe0cb40c081e71b3e309c8bf92a50ee230ac60a8c35088a1254935826b187e093c5ad4c59810633fc2d28cb902fe060468481e903fe367c62c8d231a3645fc95287711a3e32546938445092a044c4f64cff990a32e461c81e91a5533c60ff8d689953173c2f64c9d811a486a64dc2690c59324e2d783be990b32e41018c1698ef162430c4c75859a185a636c51b0a22118a630c08d01da4842626c5f923792ba60e1823a80a701540298d4322ca345a4d4c17f0302484a2fdc5fb0bd91dde28d85110e5317242e684628e4b160430c43d38e521ddc1e945fb8ca63572041c083197107261f385fb0e4a0eda07cc0fb088a2692041ccdb1a5e0c9419b824101f207244d48223189a31840208c6d01062ba46b993db01f62692574c2230892269413e829715d2189c5904c6d807a26a41118c6d08922c5458d8c75193a0ff464d4c75892a334a636c041198531861928337048234bc07c81c91352088c1928337048230c422380fb18c131361928337048234bc07c81c9182e26a40208cc3007a))) (q (q (ReplayFast.packedGroup 6 0x6a46b745f98bf235828dec68717910b8e17191bca8270dd4a0954599c1a38740f58e5ca6fb0d4c9be5457a26e35bea0b8d6f16a209f479e8d6f0dad5156118833c9adf0c246b75453817208eaa28c1a700ce4412a27c35b027a02d40c6544d8fd643dc6484f379e2e3a9c12b8f36a307377c8c18e70a8633ad4614820118753ade280850508d93ad66128d3f040a353a6e9d239039e075c99a922b03aa4e4c2e7806d286209f46e980c5156e48b417f8add0d1a40326e9cdd31d6a081475b544b8126476c120544986b60b5c16a81c32235511e3448c14a88b074417f8fc6a8870f54a20c54d08c550fe198823a9adf505c6b7543d81fa3aa26b7d43d06b60e445a8827d1e56073c0eb8d6f0b9e0814799543d86b60e445a8835b072236445d6543b8cf20b62a1cc61d21ee1b228bfc54d22fd50c69169430a86f1ff4648478186a6446438b8780a86b017c044800b01d143e687c8a9aa867123c28e5431968a2da454d942f8a860dd4648814527c150b6a1681f903da3c0aa16cddd03c2376aa15d42b03de07b46f5542b9e3e08146ee542986e64cb234bc5cb0d2e509e2bd85eca1f3074487c54259fc638340fc8fa2a7ef15440d393f7220950561b89414a84700ec11d5421841a039c1345413841a09a48a780c30c3a504c3bb541f85fe3ad2a0ec3790721506e13781db04d150660319184a1f30bfc78c42e38d720b8a819d0f9186140c6819902f0c6240c2a0bc37f27e1505630f8d83282743e49c554118d061874364540f8e3e200c99f540d841a45d61bd9174a8074cd4a01540b8a5e111c3615409a4564cd491c81d5272601b49165407a3fe1312a02d22b2472075403684c8a80748e49c98466a8030d1c36053ff89f61b2a9feca8b1b062bb28bac62722e94fee3418c9ca6db1a249b6425384a61b229fcc15102e14fde0a580e2a2ff45fc26253f587aa10aa0ccc0c50331498693086fa830b047c0c381850a5a027c59253f3868a1bea9f8c6d705263cf29f7c6d71e794fb602f806702dd4fae0b181a6a7d334f440253e78dae19629b3d36716114f968b284c8a7c7054c1ee84c8a7c343e40ce53dd8e1e0a349ec53db860e0e229ecc75d070d4f560dd911aa6a30da49a8517ba71645ec3bb41ab82a206aa9c0d1450ed14df687f870f0a661da436180990bfa4a629b7c6d91e7913c633686c1221613c49668a4e833305e487d873903321d3a9b3d33f1515360e2a28d82a6a31fac3fb8c851a7909160a78244a69f0d1c7dc8386a667017c04453319516334c50652a195da334c51951e5a5422c22071c0e323c909663a2873903a20bec12c431b8a661b0a129c31b04a60baa98cc371033d48960729224a60b14cc1a992bb030d0386275817281b7038406d52f1838604ec16b4eb59d6a4e4c7e352cf837a0b4295dd14522154aae39b8712a543334c5274259a6220c6c12c529f949e1bec5df52858386472293cd1db0012476293ac67905a549be33c82d4a4d304d409e8024a4c3449c1c352578b6a19e2925d0fd033d49161b28367153548860ab81a681b7036c012521b82660092909c2d305aa01240e552118c062c7a8e0c52f0a6629b288dc29f00490b8e1ad911b226a0a842c9419984b20b8c0cc519fa33e1c328d0ccd30e2e1fdc9708be0a33f43ec0cf517f8a26118a8b6c26b1b5a09ba6d4c1911b52064a895c13905b1447e1b38363156d41be140828d15d941b6022928e9f731d74730d0ff0ef136e603491789b5b01a48c24da9808602ea6d2d12707111efe14687be9b3f2d4413e8ea71b372d445d693931b23074413e8f169b1739847388f2f01de3a9a6c3c2a10679360e062819e9aff05140cc4d7b8af615dc34b424384860b623b8c3a70ee135861ad8d609aef071411f4d738cf23e5a6b7cddf1e2e35b603181d49ad303bc74a4d658636096a6b0c23d1abb0af419e4d4385024602691c6091a4534f63b183849a5f0d9c0cf47bf868e4d943df87f7062e1d8c1c34d2b828a150c0ce4d278c024df2669c533276d1ef666981cb007e10ca121c331048519be33787bc9a47028c11546238c4618942c94d1f86ba064268dc54d08d1345e1b793309a2b31c49a844f387d249e221ec4f3087930c61b9934e971314ec61845118a222e22686c30526dd34261ae9318806300c49224c9f869e327a64ec545193932461b78c908ed30d4c3b44d0580724a821dcc037077134061a8936699f70d7c95d4cf586f244aa678d06f0d361a8c350906c835715440d545738b6615ca669c04d25091f66212924a80e301c43ec4cb386ea43ec87b8cb2997b0de49e44cb38a8a32740ce86830282131a655c52308ea156a64fc53127a932761ba86ca992b0d4c299870f21fe061c9c0910a992315049674c8786860a341c04c858a8a43ec87b819d05c21b2a37dc5310df506ae1bd80e70355320e2eb84bf07c931f629e85588de30d7c3784c7181664e0a636c7ad0ab103e6046802f01f1042e06b810a8fab0dbc3ea4c5d8aa2314606b9104989b1564623d1890d9530c6268911e982709ac137808f26091de61a392e28ed314cc0c4472994a602845e746e18dc211a237fc6f3033d1bee05081888df3137c5e846e1a3b601ac23145fb8a46156a18ac5fd0cad0bc62d68c4c85df0bc418a82ee8b7b16c411a81ca8ae7012c1e343d982fe06041ec451b9986) (ReplayFast.packedGroup 6 0x2d12158c353056152761b7868f05da3242a48c5b12921526e1069133293308f4a4bc045292b16ac0e65493a1f60612a48c03f0399098610691430ffa1c6c8bd425d84c20c5c12e548f8e2e1fdc8aa548da25a44f4996548b8b5608fa88cc7170fee44b2158c70f21fe4464158910aa913173c6d65487869614b40948186a90b44e43ae42b98a6604a415c54838eba52061b18384a2870d4c299870f21fe450a8bdc37522f551fe87c91451a4d34ae1b68d2aa2871da48a186c2a8fb28cc54d947b8a6651e6975933ea513013494454778b4e19eaa3ad47516f20c045d6547585ee0bec5c25473848208f4a38c045253951be00e800f017151b6022804305a139f605e8e7ca37b1a248de546b81e6377a129c2530eb54fc634492dca23f0d0c1154d17a6c60e2205dc013001202ea3bbc54506ea06720c2c3750eed03fe0c281a901fd321ea2f803f05a1321609c8439270503fe68b8c8505e603fc9f88b09175a2f1488f8fb9190d4fc668b80ff27e22c4c5618be117b619c46809469a6da1faa68bc30919091d663388d16889f113c3ac9364a81f169c33c85830bd9334e1aa91c4990b03fc66993f116262eb45618bdb06da1b5c7a68c8526c9334e669835d238a0612669c0ff19a643cc0c280ff06ee334e9f88b13175a2b0c52d940f19a538360f78e0c8d7f1824604421d843a1afaa33c5ab0b4e0b5aa32c3d5280f1534a03545b8c3a030c136538fa71e09b23f2d45b0fd51d363a687e4a8c74fa4366538584264e12a30c1b9036e09aa977d38b06ea1514977545f85a24a840e5462b8d1e1b3a314c6290c56164a2c0c5a50bda1604309545ba1ee516ca2ec61d2715516e1b6817921f643dc3bb82e501861d3c104826ea8af5084036826885cb0dbc2a28c9d05ca06726c3c6b91b0d5156144829716555086a10826e9b2337ac6ee81e51bb506160c293f11b2106161848184a82f197c8a48678a6cf4b0c25752af86860e1a330c2d525421982370d13d285110e695092af05a106160c284390dc21b5c1ae941c8dc310e436984390dc21b5a955d0ff25c534263f592e28dc34aac0c291130a0a14049c1843906ba03ac3708391030a04e41ae83291a124a847958f330cf21a8c32f8f3a8dc3194437052ab830a04e41ae80ff07220ca41b093671a124a8413b867916be2d142c4865f0c121a2430c8f8ca5430b442da82d4a0df1a0c266443981fe0e5c79e906f08722d428d0c2d30b62484a536c35125c510e614082771625094e87b8c9c830b094c0c2945484a70d54a0e818514660dcc07f8a2106a2082c13b8a0d1b061c6c3998d2314d90616a0b8184844f0dac87b874504a61d3a0ccc20b044d061607f818523422c4a0c2c355087250740cc8373254209dc10581850536082c1a781770e9e1c346694185813e0d3c07f82d305aa06f49558184a54303fc9b3443981fe4a8438b87f725c22d920ccc199087251569f88a5aa7fb44541c344398cda066407f843916262bb41a2906f06ca0e1c998d11522154aee2218d04a3cb175c34944b38d1a121c26a8145096506661aa941d033113c61c5880288734aec6694199a66219b407f837323ca4d9c0cc8439141906661a8820b04ee06646c187eb0e3e200c27852aba556089a9b3d3fd0e3e200c9b353318cda03fc998544986f243caa0fc1d1283d3f3e0fd8fcea66328cc95d92a088734aec99842158a32025421c8214a3cb479455b870d06e643ec6c1542ba856378478c81f11e8d509e893838488a311e414283730c3e11426cfd1db001247226cdc293052e2fa26c8cbad16a2366c6cf8d91018a07545619423829e491a99ad3351fa95086315918504d1503e386936da1ee4cfa161c331058608f294fc29304fa2d427d5c36b26d9387670e8fd503c63eaa496c35b057a51522fcc35b0386508a171c5cb284e1a4a132c27d052e2db207fd41705c603fc1bb837b158615145d6836106b61a2499f8c150ffa200c061870f0e3e24b40ce814517ca15349be85f914b609948b2846d0a0a06422fcc2e301fe505c1bb837b15862eb43448c1506c217e45ed5153815a025a87cc3530df5374e0f38e008bf3151406185f904d9321664287ea8bf318743138be9052e454a07fc5f901fe0b8c1be939303aa01b49234d6f81c6491a676c687182924b608f813914b624a61a991188bf3505c07f8b510dae2eb43448f3d1f323ca41278be11f2619c48a0865f1f2d03fe18482e301fe0de46b68dd281ff0b8c1bc836106b617e45a28ab704fa03146c1871b0e3a1c3c3818929027206347958f17013207b407f4929949e0d4c94f45f985c60de42fc82ff1e5603d47a145f9a88e43e2178c6d3072d0b8e6b7945b1252189ca109457282e516c49485d5175a0bc44968d6f041a2fa436c8ced0bf20b8c2bd86930d120a5c8254929a8ae505c5618bad06de35bc106826f0186503c3bb42f19ade0bc43138d6f282e515c5d6945b158615141ba820d04de030ca07819e85e3515ca0b945b158615141ba9421125a35bc106835b17d21b64676892904de18742ea862927160b8c3fe857b038a4df411e8a5b05e213f2494cac3125224b4061806901be067c38d90ff26fa296c5ed852f0c021af43369449027a04d49125421a82e515c6b7945d284235baa2ed41315854f861ba854527c24e2a2fcc6bb0bf1515e1849456a8b7)) (q (ReplayFast.packedGroup 6 0x4ca290dc0432435552e3878c9eaa93427c85c83fb1c894b961ad92e4aa8f09ec9ed5545807a486aaa1c29f05b13c2e7988f1d03be3c2a556c3071559547e78c81e91bc12a5679a8f2f1e5a110c54a5335a66a547a8b7c53f22dd5506032803f01111c6638c819ca8d73a9ca358f2ea66714fc9dd819c9abb00fc99942c5858a3572a9fcaff139a4f14522553d82de0b2c0b9553b827604cc071424386b6011c02582429b9b373473a80f71bcd373607d80fd1b9954e626c84df17bd123e1f28583091d54de14f9536897f12fc22e553782660472a9ac15109d61312a99cf391e561aa4799553183c23c12a97c525280154b613b8b4e93ef266c4fb511ba26a446c19e4f2384a20934791552b8f0a156a4f8c9f12a530f54a93c4df09c6279a4fbc9f715ce0a244d9499b8526266aa92c5830aee19e2a91c1b524eb06ec93a55218bd20f1a9fec34727fa5002a0fd5210526507aa90c98904f6263aa0fc27d15212a5654a941f156149d62c8857f24e9547e5488273150554763bc83472251546e87f9364a9c314fc1b386fea953137c4ca54a795060a244c7549f8b72067aa3ec3711aa12ab617f8aac90f3225c9b28878a77b4e7c541539788fa11dc5a946f989c61be2988c36b26214e4626f89a6a71311dc5ec537b89be2b3a9bcc50302394cd613d828714f94c3629f8367277911b6289846c8cbf0b5432f9126a4df1e142ae499b84f60a1c4cd5127a54249ba7dfc35115cd27de13e827313411eee06b93ca8cff0054004813e8c57327c89392ae863b0da43dd932c84bb163c2be867e84b709cc12d4229a6f20d641148ba325a62cdc99a8b7884534de41ac826526f608a49c4931713ae0a7417b836f1376187c13f81d10c5627dc2a6825d2a3a265a12ec37904b908a69bd937906b20c7439d92d32a2a529c11485451f7e09fc986422995160a2c114530da61a4e427dfcaed037e2bb45af86051f7d4e46a4f8b09177e06fc1a48605295108a65458a9b156e2b4c0df83492722082c3028228863b4dec9bc835904ca26ac4eb9211132e05e418e92d313750c761b7828b06920c729bdd37906b209944fc873b15c24b4c0bc837516da2f3414e937b271302cc0c6916b065608ec990c24100924c829bdd50116560d24139820b0d7e4dea7dfc5791f7d4de69bc8ba316f24e2457d9317266a2cda9c4d37917462de4145868927120b8c82553918516187c9c8425b8416096a9bcd4e10e764de45068a4f06ea15149cb9317261a28ca9cbd379272e546c5105379a72e538439d9379262e547c99a947caa3f2adc5a28c518a8a3144896533584fe187c99a5379a72e538439d9378aa3b15149865379a6f2546ca3d8a8aa6f32c2430181bf05164de29cbd4e10e7629ec570947b17994c3617b930c8c8b187c1a7864484534e5c114551b837e0a2c35f9378a95308a4a548730a9c309944fc94e1262e272468689aaa9c309944fc89bb0c3e09fc2f19045207e47868d685c923c10c6e1a9870f21fe1da418d809929c14b66618913d1a4d314689e8c308e7715441bc8c508d9f187c2a28179053a0dbc13c92d904161ff438d873b0d9e0674173825aaa3344f43615517853a4b62a8ac67d25720632a89c61717364122a88c5b50cf52e6e3398b9a8a1353942848592a93f527c584550f8c7a40b2a86c0b52a1704dc0c6550982be069a284c509003e03a28e8c45f085118ae1b7868f0c5647449884d6583a20bfc6b29310aa0f07546b6806d02d94cd682281d1266953cea7993268e9351a49b242e98f76324212ec1a7220a050406182e90e9209723acc5450eb15416a3492f8a90b0bdc1b9930ca443153c910545586d20d04a424d9b83e23f52132c2651b363cf2132d4551e7a4c5c132550386964cda6c1c3731b0554060df8b2aa9ff06fc78a5455a8aa3cf2a7ec1bf1e090c7630f820b063953ee12b8fd48f5305043d454f9a5f22c92a7bc473205901ce1f08072a9eb0d1c36154f3869a089e87b822709f64b32a11c0e328460092a78c48b023a0cd428e46658bae1992a77c67329db185c7cb54eba2f61faa96cc20b06921b9a936c52f22a91b161a686c48e672e145618545175a4b6497c8be0855b1ccc37382ad045148461ac926c8d7f1afc30092108d7f1afc59554a38696528aa74c6731f2d44661a591190df5539e2d88610a9cb007400b80e88d671a3426a86b2a90b52141c354e38c2e3ce2a70c5fd047d4b161b592c4973719c45cd547f86a651faa6fc321048119a6334848b0549537617a948084c30ddc1ab8260a9b743bc99f54d9853a0ada91bc501246d518e1b494628cd7123433554d7a7921a52a6acf3d29a73ac407a8f78a9a303c46f954cf8036003405c517ba1f643dc8bd42b58e7e0ad2a66c6d3262d532e1a094b88c5715043154227853a089aa64c3d50861531e1409261868a4982a52c34529495316a43914525f10ac61a982b09a7b451487c42b18ffa20141588d3ca98700ec05c54c18c021142a5fc379297b0d5c1ca42278d12089aa5dd4930eb552e61b494a0a96f0b9c64e54b58eb652ce87b932ca66f1a241b782f9053a05e42a28c9d182a1d5c3ff80c304121d1c99b8268a963030c60a54af8ffa4cb2a56c4a9033952ae2e68592a95343dc61853cd8cbe4f3434954a786e60dbc5a254a586d2528e89c875d29430c0c1c2549f8416) (ReplayFast.packedGroup 6 0x61a9ebc06927ad4e16a1e8466a55b0dccab641d783ae07542bb92ac8967150c2594d7f86da35fa8e0c5252381037e06f93848cd70a8c3355461866e014c2fe83250481445e1a891169827518460953b98a8a4ee23c6c5410f191d5e1b78756a64b0d7c992456f87d215ba02ac52500a94b6e1b492daaa9b15f42f8551f86de2cea7e4c3451f9151b60fb81df1fdd509e3d78c7c9bf337e4ab3521381ae04428c5c37310f938ae29e918b0ab1257e2be858b0c31198671583ff1ca111861a886c088370d3c0c442158aa656c44af841b08c2116c10a80cf01a6193c2a992130dae0d6cac38c7121e64a1c194832d065e14dc891921b0cc1484e4af8215019e034c2a986d706aa43cc089832928da10e40999523004a163c2be9212a6a34d449b2495f8222085226bc4d71282134449e44d789ae13744af529389be28227e9d3cf15fd106e2a9841b0dad3f26a1381889c3f04cc9494dd39c2a078c7e54a9583a23f4a20dc21506aa0c2439d81130222023c069841b02ea5534a919597243527c6292855888370d5410a811306120e44194946d083604e4638945e8837133c1aa821502260c241c8832928da04440698361011e1cec9bf8525083602fa432c67110c926264c48fd703d2387a4c4c1ff1ba5179e7088fc903da401220dd52328da030c04785e724364a8489382d1078e160c11b8dad1aa22a54a8f81ff03ce377210ac41b0c4e27c4ad082150c3a133c2928dd10a7a15643d690f7131156ce29f85590f5a43dc9c5547d818a51f2acdc6c30fea1e1463e50f5992a1da419890f48837154cad8841aa3570d9c8d54c4d8a7e0dd4626441b8aa61b5c20d821519a656d42335319a6ca26828f5c07108cd381e0629318883727c410a85532b721734385841b2b3605b409d813309de381c2bf85f09c0f0e9468d83e123d527c610a959b2ac6334cad986510c4a075c6e88e072a4e27c421855bd86fa0cf2addc50f0a3211a2703ce071e6156e63288466ab6f153426255b5a47250aaad9d59b02ea04cc09d81732b42085423383a500de558c1aa9523004a10ec68d954c88db142c23647198e32156aaaac5db0b2551ae29f870d0e1e43ec3d7819f01ea156aa1ecd1b07c948f691e84c29ba351acaaa943d1ba156c618486d6a7d70d148ca4e07a7d639440f58e06ab5f15dc1f2552baa56200a623cc470ab53a7e3048e9eab5b14f49ac55ab88923cb2ad4c43b08c9569e29e836906864652ad2c53d06d24652ad0c551042a154cad055a38aba11541c455a1a20a0de436b559f889239d2acec1df03ea38124c4d38b0d9a26241b5898cab0f06d4ac3528586b608f49428240842b566c10a86510fc250aaacdc3092ac550c61b4918c9d6b50c475a55998a1e146423155978a9a1dc2acad3cf1319564e6ef8f3303e23c5aab7d56f279e273aac8c4072109563e9e7899e904320942378820a86350c40ff82031ad50856ac7959300d615b403480e5042a558caca86532b21565618492872226367aac9c2152ac6564c1849136ab270854ab1835b2896194c9c99591861250aaac7d4492ac556363798184ab170ea42c785850d261332ac4c3450311561e0dc823cab0b1c3c3ae958386d20e12ac0c5230a422d6aaa9d3c51405529ea5382932aa555fe2d88618aafb1a9c799557b86d2223a949c48b252555e61a1836904ea0e1aabbd577142e0a045085577851a09dc5144c9f993e1c5c3fb9364a343138c52f4215842a154c36b8309234155d623e847709be2faaab9c48d224d55ae9b28986a42719e490951a18dae0d5436b8391065255ac32a91af234155c670a81ed1f9555be23793cf13a146be2d691af0c3155aeab585f12426160c33c556b8b4e16ac16955698a7a156aaaec521279d4fae0f482031fe54ed6ab583c0a5cb1f5c9da83e4a3b30da49fe458986ee48e2121c04d04850856ab482150b1210b48be86548b13558c2c4835b042a194c8ec90f30656472412052bf8d1229328f3c4d909be2b5a8ecd5690ada444a161c35b058543ae29187b18a42253a2f3cd51279e22222c4c2152ad21624216917d0caa162610a858923ce55a406185e9078e10ac26791832ac643cc1bc853d0a4a43aa2c4c35d042a55a42b691d903250856ab48009042a0d6c0e18589085a10c4023804b04760cc4195809305a215449f54589842a070c1ad95690bbe194c11f823d0086011c19892e508560b4433684cf05e6149429e8559257e1ec210ad569042a10b41de804b009a558c9d985890cf20c2416b42158aa655a42f385e9042a4dfc36b50eb8ab21eb43d790fb0e1e0614aae4215801e0044aa8817d0aa2118c875859305421b5c1aa8379042955b629e8c4caad70d7409e8047031955a6ab183092ad2194c8b2942aaad30d54184952307aa01ac1d2865508360c240ba953b2a99460e6e69182aacf3e9c7e681e31c2d55962938521130150ce14f943298ef15ec63b55638aa61b5aa19c335054250ca6fcd5631c0e077c6fc556383ea07a47ce556186ea3542aafc34727bd55764c38973193e264aaadd55b102a09d4408555b851a0a0445455598afe163430c55578b624ac2949c29f25251c962bb8724a77714fc9dd819aaaab51ac07880f51bcd554e4c38287294d5546005800901d1553e1ad82d4a85b50b46f08f0703ea3caaaa6c17502e604cc0ac532989c6)))) (q (q (q (ReplayFast.packedGroup 6 0x9bc91c8b6104a231fa21cc0650c6618741d28339064e0cbc283843909e609bc91c81eb1a4113ce083808f239200940988190887317f419c832704823194223822316410f5e019801b07ae16d4319861d0bfa350432a8d5908862fc420e84f31a950f5e01986330c3a17f41d2801b0d761ae40da85931a82195422183d717e10ed600181b5076a00fc0e582170a1e0e940da85070d76146419d86650b2e00cc22186310f921dbc90a919d18f600dc350843902ce313a265c0330c6617f46be84431a9e35f430e801b0caa2fc420e8daf099616d46de84f38926300a265c01b17e2187419781b52aaa1ef4696914f049e2d82242c247049e48e4610446b8006332a1f1c1eb19690f466c085b1076b3614af4403380063634a558d9d0066000c6c694ab1b3a0e9435d85190676143c28381b50b6a199416695da80931aecabf40339b4e1a6c3538dab2a223662001cccf198a006c35d86b9036a35e401985ab0b92164c008928f039a01248d6801106720c9c283862f0ca209041f184431abe000c64687e1076a0f4462443e38022141c6a991fb0fc234c40f48c3d07a3041c88991c880931aec6154033998a00cc2218445009236dc4998c72809335e46628033088a0f8a019cd790792006c01992a3009236dc8ef8d4f0fc219046968bf103ce10a4216816b1ad5012601992a31af233141e4801b23be1f841e892150ece1dac8d2878b29ce41dc242863d1a6100ce6bc803308d624cc639804907a2312a235c0330c5e35e466283c90036132c6db8d4f18e6000c64487e11a5a07a40f38c3b1ad6041c6e08d5c8007167402c80f5090a15bc3c48787000611ac8b391a50dfa0004064857104e6182a265cd7900660f8e1e485190a1e11941e8c3c90fc20f4402284cb1a32080c1008c2107c63472265c045079207c40f581ef184a34fc1f1c05f020e45ca1e8cc5f03d6316a024c3c90a32143c61c40339af2331402483e30c5e13cc00d86b91aa6353c640859d00661f843b38d19234a07c40f783d1184a34fc2528399245e46da1f1c049198a18bc2798d79003603ec61f86b91b6e32242ce80330fc21d9c69691a507a21294343922f1b7d01266bc864f0b6235e46c98d3b009207c426540499a76357c0f58c3b003607ac0f38d6b073201246de83e3194230bc6df54e781f632ea279c05901de13ca63fcc89190207ac63f4d93879214642878d92a5471aeca7351fb8792477e28c91dea2e702246e0c16b0851364e3f084649b1f1944acc4033806657926bcc3c92b3130be6178d7c8f831ae43e04c2f87721d9c8d295eb0bb241dc69644cb83d2353a024c049254510e634d95e71b650f8e6e0869b1b8d0ed669d81e91abd006e1f3801b07860ed41f183f507de35d21f1cc3307d230b21dac01b07ce0f0c1da8c2f2bda35c200dc01b00be143c1da851908c9006e01f83b500360e8c2be8585039a0f9c19383350996575caf887cf1b2635f41f48d9c80370c9c19a801b1af247ec944401b87ce00fc04483e300360ed41938335036a132c0b3816b1b1e4d3421c81c69b1f00fc1f383b50a320ce404483e3099605ac04b80cd2726363c66283e91995363e6a48d6703ce34921f1c03f066a14540da802507c635e61f383b50786132e2658d791b1e0fa46cc4d7987fa0fac6c644cb9ae235d41f88d7887c705840b3811c876b0f8c1da95ef22e6132caee816b246a5762265c3b5099657ba8fdd1fb2be145cea5584cb1af90ed68b994ab07c60ed46be517387c60f9c20783c30d7235e46c291731b113616351869b1ac60b346c246318bee18c430555ef87c60ed4616472b8d36310a1f1c3a50d761ae40da872b0b260f8c39595ef07fe100c20383e7186606d41d28339066a145401f9541039636640b08167023a00949a6934aabe3059c0b582d48e5757bc1ff8407075616d461995dd1b4e05ac3548d668aeb06bc32e82e70aea1cac0e955ef99b252ae0da85ab2955555635d86b9074a555292bc6b924ad544635c9172a3cb1ae48f251738bae45ca166c6b9059a5442af6c4011b1957ae35c8692a9571aec35c83a5295557a635d85190676143c2838d891ae20e9433255e78d7219e2af2c449076d578e3438b42921b1a1c48655e1864e0cbc1c886d4abbb57746bc83ff1b31577e2628694abbb100c2048d74899716dc26555db9b561a8c6b355d99b121a8c6b155d7abae0fcc1ff8d70abaf36341f68d74abab11d4300805493df180c30489ee879f0d640c6400187d2110c2ce83cf00020eda2f7c5c90ca217baae9cd9103fa07c478155bf86d21494adf55d189be148463e425f870e0c4412f55cf8c3e4632ae6c3670a7e4652ae5c3510c0601523e1c75d0ec21c3c87f87850f86442aa40c2fd290157262a58379034d51c61669470a84b50940f681e11bf90f462e383d0983711240198c1b0f6d070601c81c0a6c70da42a0936327b55406a808ba2ab8f2c9c3048c0293d7571c4f5846f13dd571e23e847717e1571633f9398ab871dbc1dd55c188f612044f2522186f24882a5dd4bb071156fe1a38c7d2ada1ebc3dc90ff0ec6500434f8384ab6b1f7ca00443f89be19c429784870a764da43d687af0f1e43fc24d86c10d7a0c4c21f879eab630d1c147860326764abaad0c3030639565e1ba932ca9430d04a5055678a7613642ac535da5f219dc9ae543d8696) (ReplayFast.packedGroup 6 0x30e2627cde11e7e0fbc7a04c4b868252d4a5c4c498db60992622c2ff03a23f82621c6872276327261fcfa91f4207a46fd4c3b86120e5a61cc347268530be1a6912525f130ae2568efc97e3153ca9a4b53810e05d2476c67111d92c862408824936f0dcc71548ed8ce623b24c4c3692ad925ae6f981e31e5125160a08683099124663d790ff25f123ce2688558918b11dc2ad48bb8d9621968c4855690b344f43bc480f901e256c30488c4901f180430188ba8f7b11ac770477183ee077c7f944cb8996407a395c547098903061bc80c08e330ddc8da4665844a112445d4571a7e24b3228dc53f06da1c621dac6d300070f5c2c5857d074a0e8c2b883b50cca000c28d85630a6a184442f842b10e618047ab8f71088a11e473b8809020e48ca28dc3d70ae20ed4001826789da466a001c51b10b214d42c58585074a0e9c1d183a90a9214740018cb12b3211943168267196a077c65d466599de15c42be83a70b1e0ea433c8f9710ca14d439543b587ae15f42c783b50cca14d44328d728ccb47bc1dac3b507ae15c43688771101e19923b8c3d70ae20ed43de83a5074610a432887708ccb1ef428d83a5074e0ea442c89190a6a48fc1b4851d112614e42a3938b1282199440186870e3e3dfca568f68901f18743b8c5490ee10ed61d283a70746143c0018cef1962118c32883b48e57152428e457182f615f42c788650cf2338a28dc3a507461cac479880f0a3633241f4857091e70e9466583ed11e63362407c80f074e0ea441485610ac61472414c3a511e60f42407c72b074a3dac40783eb0ae23e02395c72b074a0e8c6628f5d1e9e330c1f887bd1ea50f5e1d188291ea20f5c41488f3128a0fb47b7494590520e947af48f387ce20ce2c2954c90530f5c1f385850afa17c41d283a310523d3c1f98f5490530fa41ff8f62901f0e941d18f5d07d23daa2cec59d12511f2622690f88f0306c40d986e68bcf0a0c8c044418a664ce438343d788820f5c4b287c90bce1e044b2857d0b1e126433c8f7487af179c1eb8571999a333c3de8f7887af0f5c2b88787874a0e8c3c345718f92179c0c18011003e02e47b68571129e20a40508e748f0f021c215444188821f243c387af0e1e43fc3b484490e0d1e1e2f385332ad111062f383d70a661e1c3e487af0882253a226c0a108991f262f3872a8f0f156c29c83a50752156c979853f12aa54d444b472b87463d42332c5850b1e1a422f3c3d70e56179c3c383a30cca25946628f5d19861ef62b1856122451e261d283a70aa21e22332c57d0b1e19e41d186711eb1179e3c384cf0a6619942f394268f13035c23246658f0e14cc33287af0f11199687f86648e5716d4395894e8f13133c63e472b87ae11043d787dd0f121e1c27586710f0e133c29983a5074631f4395896b085a177c34386ae8f1313b43c3c3a5074610ac043858f0afa19e41d187870f12209433885b51eb11e263c3858f0afa19e41a983a30ce24b8c3fa838b0ed203ec80c857120691e1e0088183003e02e41d18829129e02842da8e728e575314043883301fe23ca37ec4471ead19968858671129d18c623a8477010e20e2305c4d912aa11dc043882c8bcf0d4c38790ff28161da22e9c80f08ee225a2dac4450886165a2ced1450e0d110638790ff1252126488543d7888215f42c783a3127a19e4338878107ae3df2248c66d023e4c12220c441127a12942c2857d0b1e19e434886710d0e3e52220c4cf126e16742998177128213a44a285590f5e1c3c87f89290ed2442c38384410ea2124449e459d8a822504274853d1289165e9c087068ae3124c24a930489e726242f343bb89320eea265d037095a3baa24bc35925a512161a886030a4a1b0a1e8c3d11ef63db41f98f6088d711ac76e84ab1ed111ae25484a71dc510e61eb8ec309263b221ebc497092a3d621e8c3d11ede0fdc7af43d188120fc47b143b599b207dc65d433b8bc617945fe42cd84fe4c0a137c35322521c1a024c24f16cd00ce2a986d280374a9c001c46b22ca000c23594ab003607c41018d188037353c0f48d2c800700cc00181b5003616aca558d71009209bc6ca84432b321aec35c85c90b26256c3288d9684df000ca5592a30ca6365a024c003003652ac6a280330c5e19049518d948037000c66581b504de0b3400d8c3d0b62555461281eb1841006e00181b507a2006c1d286b9036a495c19d86a70d42370c6e292a30092175c306433b874a1aec28c833b0a1e141c0da8db11b6616c434d86651b69006e019801b083a48d41da816122ca11146528bb1196a0b9c67443b599ba24cc62942cd84de0e94019801b0d760ce435c832f036a36dc6be8c3b126616c463995550b26353c2228d2d0ba603ec6dd826b049e2d4c04389b684df09bc1668cd9198a45940198443074a006c35d86b9036a0ed42e985930b6a0f5c69b84390d4e34a221ccd37083a059c92c8c9687af07ac0f78d591a7e1a9c0b58d4a876b34cc0f58d54859b09bc1d286bb0d7206d461d8c410ba6164c2da8c430d361a9c6229511186d09be1da8c2500660ed46168443187618cc30e85fd06720cbc242865516c209bc1358eb500d645e4166872b18890ed601986330c3a17f41d2801b064e141c0da803f00ca132c2cb83d70caa10e42218c1b17e2107413784f3076a31bc2da86a718f109be30e8339065e)) (q (ReplayFast.packedGroup 6 0x66c284c5850b1618542c7857d0a1200648bb85d30006244c07486e10c32232c46b878789be4f3a370c0190b0a18548bb858f0d2603a47528eab1d5e3a9c12786891195185600f80e90b0a00641bb9185229d066e00f80e90b0a066c1bb820d22d9066e2c2858f0d2615f400c801122ee066c12ec379197a43cc31881cd04ba23b47ff8fc103be411a0cdc01f01d20e940cd856d19f5066e00189130a7a0e94332861510a220fc9a988030e3e066c6bf814110d61534ac546158cca03a41d283a708c615343188c150006244c07483a7074a118c2a686310a7a18542e983530f621b2c3fe90ff11061b0c10a85fd010e20cc32a4665818603a41d284668c333c8c79b4615872e0c2412e88ed1f2d182e059823a8ba7000c29289128b3f14f446244d790ca4d4a213c6d324210ed63388460875325ac78a43a3a4a20e8c0f981f703be3f721d1c3a903c23f3a12fc4d9278907668aa84d925f5008e06c826c803f000c489801f00462084875858500320e9c074938501860e94231854d01b21e2466492f51126250426c8d508047008c4af8f708047007c001891321d6209441484cf004614f42ab87ad21ee4b3445840238006244c00f88251052133c87586090a7a155c3d690f7259a240a00fc01f076a162c2be801f0c2a097c407401f83b2182c0088023003e02fc45b878683b3004400f8023017e097c1f381d90c16109c9598f090b3e162c2be861909ae0e8a2cfc5850afa0e942c7815f06121a4c33d84c911da18c486643a381d20e8c8308e97200e418c827859f1835135e2c5857d0c320e8c26b81f31d1e199480944d783e6409a0ecc02304be135c008801f017e460a011c01f00460d6407483a50ada36a2011c25f002215f40e58f0901d20e940118019003e15b423380d922b607648fb881284bf03a41d283a708c6510c23385510ba6036412f887d11421b8443c425f874a03a423380c304be133c44b48b7884e044a2e9c3a501d2119c06183a708c6154412f84cf0006244c2e988978006244c29295608c1703a42c5857d2765097e1d183a5085610a49598003122603a41d390eb08c6510c23385510186097c2e9860b2ac1097e07483a508ce008c00c8011003e03640ec825f1e15217e00d8d0319fa124c6884825926e182445b48179e12204eace8dd2901344f49b2462d82ce06421ebcf9b1f4a07a46fa43a99f8e079480440e981d2000c48940e9a1d603a41d483d689af202400f8011017220942c5857d102618640538e9e875318b431380e90c3a0ea464487b123190ea630e80e90a7a0d6487583a906f232f440b862d074a0e8c26784d7085219441ca43a9a1d60ea240bc5570f5a43dc36687b186e60dbc46543d78a7a23442ad43a981d214f430e952b2716462c36640e981d21e2430e83a907ae24dc44b882906ea133c3d88e2a87af18b41d486270a7a18741d2852308de224c97a938b1c56200c267871f0f0a067c0ce80c30282501cab38940875303a4316861d0c4e0ea444b887d0a460dcc12f8e2a875303a430e837504be43ac715425f899e1e1a074c53d0c5a18741d28019074e007c12f88250a46189c40b83730d9a200c3c283a901d211942a6956710590ea630e853d04be18b44128627102e0dcc36688030f0a148c63e8821074a0e8c1d484cf08562fc4305425f8a7a18b430e83a5074e11dc31388d506e61b344008803100a1cf438f87631b06174c2a8846501860f5c48e828104bd0f5e23b862d0c4e235430e853d06e61b34401871f1b06174c2a88821074a0e8c1eb835906f2069c6a283950ca2057c21643d788ee0f5c42f4821904211dc23e893691a318b430e87ad21ee2342590c5010999256e0e6823c929f030c977490daa324e2a468c6cd06d20dcc31388d091e711142218e76901f203c86446c780a61b1c65c483986ca0e1a363c63f19ad1a6e7a8959f1ee118b6001862c8c631a24486462d8b0a162c31686310c3a1a6c36989130d8e20e47bc46c78d8e0e941d380d908ca14e448990eb099e15f42ac894f11e632a438c469b922643ac2c2858b0c5a1b1c31884cf0c3a0e941d3869b1072036423285390da6253c1bb916b2b6632924aac0870221253e48990eb129d1a6e36990c512aa1a6c86849558b0a163c349469b8afa163c34d8679219d253e2ac87ad21ee38ac9c5957a92930d3c111818891e71eb43d790f721fe4e2c43c47ab80360ce4193823c8d8f0e941d3855101ce1192318c61d0b16161431689490352000c48983a5074614f436388030e3e1e143d585230ab618c421547ab8006244c29e83a50752225c1ba819d028256dc4aa894f0a4223ca363c00312260ea429e86c727161a0c8f987ab114125260d48003122620a44a488930a7a4e2c4018785195624da41ccb21107211dc4ad4d4586b20e42590c475164134ee1a391929a6f149c1a295cc99d314941a395cc908f0f5c42349eb93d611d4ae04ce3850e4aba666c4550709332627788289987552c3d74ca587ae20fa441c83f225a220a650d2e90f5d325e93787f4991b3f0c82481df20013226293852310bd32061d2854f02a2562a63fc52d0cea4482639d585030d1e4ea438793093d25963398f389227244c4b285850afa163c33c8c7298f710e47634c79a22a4f7a625c369189531ce3498671229531be173905a98bf0fbc6f54c538ce2) (ReplayFast.packedGroup 6 0x4ad446d8190920f14ec43549038916055426348fda65a23b6877853891b757240018cf491af14fc70348d5868e4cec1c348d1868a027c9ee841a919714f429086eb25f123161ea95b6916f2d1c8eb8baf01ea3de41bf927c916311dc2a18523114f156c450c7ad21ee565a44ec34518e5225e08f870f1251224e140837f26dd223e36a8568911306a45a347938a5a04a43c94235846208d419e4883810a01fc0124003811e010c001487da20a21e618f819290e70a346d293b681e73ddc75780f31be121ae290855881f324a407c87688963121c29d84b089270cd4193801b0925000e001910690bf000c910485180064f52423c0032a7520ce001911a905b000c90d4829800655123e2c00324d11f060019422848b000c12247b7800635ba314c0030c51188e00186228edf000c9fb470b80064892071c00301c5036e00180da8de3000c609460d80061bc22efc0030c19055e00181568b2b000c9a645198006345225dc003238d00960018024807300e428c84bb0b29170e292959a897712ec28c85df00723ad225dccef0072170c28c801b064e0cd425d816705a220a225dc4bb19960fcc66746df8a564d7225dc70b00e20cd425d85df0f6e06dcaaa876f0b5e006c19382d30dbe20a23dbc1b72aaa16b4385876f8caa5782385d2390c4e578236fc6df0d46358c1ff8d668dbf36241ff8daa8d7744f464e459580361aec2ca8cf88d77006c0fd81ef19e5143e287851523ca577a2e1c519007233543568cbe8b2b07ec0f28d1c8b27164c57a860115f9164e3048603172d146601c85190b26006c69f8cf703f230922c9c01b0b2630a40f98c1c8b27006c0fa81ff19f1146666c8cef00720cbc19383910b2633bc01c832f064e0e4436a85190ca2143c2318cef0dae13a492645938a1e141c2b286d68a131694329861289270b4433d4039807232ea224c5331f9106b60fb81df1a5900e601c81ad19b10ce62bf8610835f006c19c8327183d06b60fb801b196100e60018cef00361aec19c86b9064e06bc0db85cf0f82164c2f98c690f9e16542d48651047a124c01c81ad198a337400d8cb104422c540fa8443089230cc8fb8c6a835b06b46ba8d810b8647dc284844718c9170e00d8cfd03ea30b20d6c0030d721aec0db85930b2a1f042e18da11b4e36ac32e8da300363c240d6839b0bee16fc36f87c50f6e31ac0fa91f71865170e20083fd0b8636c40b58c3c8b87110c60c850980360c9c283816523ee065428482210446315a284c01b066a0c9c16c8a1b1636328c57a40398036352467b8d551aa635046ac8d5b035a00e42fb8443073616fc32e87a70ede4aec1dd840119320594612449399de17cc32895ba835f33bc35d8339065e20b40d785cd08be194464d41af8b9a06bc9078c690f9e14246a58d491aa635046ac844307fa124c5f5450986720cbc13585cd0be2165400d8327047a1464907850900ca4e148fb85c30e163c240ef8d248e17006c3858d0f03be34ca385c01b0e16093c0ef885f1a1633f42218b5a8e1734c46908c5b07fa306a2e1c01b1a06077c694450986720cbc13588470a12170c3858d99080230da385c40507fa30ca2e1c833003633cc42f824f16a9142600d85091a1d06bea88870b0b9a006c19c8327241e31a43e785f1047a16540d788511a1e33cc6858d13194e33f4688824f0b8617dc02d839b0ae921460ef8d251a7234c4690822108861a2458141af803634646a48d5319ee35546ad8d411ab206bc2e185f7088600e41cd865d0f4e19c4ae148479a4207a4616482d905a33ba419c1df03ea3082416cd8f0be520a630b92fd19c9203e1b383450a4e0624387946b27b119966a190fd1b0518c614c848123290f66198832305a10e9e00180af231d0e96ad58e7081d3000c1ec80268023564c0088deb03d23c7a008c20303d63772001c003122603a400884cf1052137c49e4011874a199400843a5802218c40018913074a0e9c34489070a9a57449dc87ac802300441b480031226203c44e8521108e55b2318c0e90006203c3188cc9112518c631886658cca3052074c0e9074a119c061882d19da20b407483a7288600441b48003122620cc428886589b255b2416c3a501d2119c06183a72886004440788a1060e52ec149827b105a036446d48518006244c290880f1139211e4078689111120fe29e935a9067203c34388a0904b12b47b04821851a4aba409c3452901203e07483a5074e154423147b18d0e4b6a008c0111246203c44783750006244c290801101d20e9426f8d51266655b406181410d061a1c3d8480f802232044938003122614842688c7d0f5a43dc64888fc8f6348b449347898ce214ac3c646e189020a64ad1461986d214f42928d3a8c2b43ec87b855f128a4d622e9c3470c35163e986861b04a238aa2c5c47b10ca30c229cc3452b0514266aa81f51881007e06186188023162c00f85090022000c48980e9074a0e9c2b6846308ce15340618cfb0a72229c439896f030a149c87d87ad2acd14e600f850901d20e942b68cfb0a120e94074846701b2030c1d384630a72162c6528847206606122bec28506e64c0a284c011000615f4284458b8022000c2bec01f06f215f22c2c53d186115f61ab86d3072909761b995ce83373ae4a7d904480330ddc8a740118b0a15f400c80110b1e1854349917704ba))) (q (q (ReplayFast.packedGroup 6 0x44b4336811f11de0b641ad8951014e22fa10fc369036a0bf44848687265a4d8c61687fd115e1c3c789821f0ed131963ad90fb21ee230a430c1df03ee3fe2426c861109930de295867109aa56d2430c2fd10c130962928347060631e48aa4c1fa2c2559a430c36310c13076273856a91ef307c73b8c1d11ed24be1b18365118222b446448f7984a39b2471d3310709230e0c2945b271523061b3836311092186a8e8860915b06dc0dc837b193122ae29e86cc908314949fe4715836e06e499746f18de230dc408828f10691bc640d892f052222ca309c6131152233414788e08c27184c45982831185184e13a8279125d005e3098309036a005c18f92750c27005c1bb857f0b2206d4475867b0c2622bc47188c904e606fc7d446138afe164433d80170b0e1a4c4758377036a184c45488c7037e1a247e046138afe164433d81b703a21a247ff43e38c3a066c128824f1d65089638a92ca8443137cab640178afe164400b82250cf60f8c47581b51a22356411095591b850f8e112857f0b22005c33d858d183635646e383e30da2184c4618dc30c82369a1f1c225115a2304292853d22aa1fac87b92cd115d089600b8327035b0c24a914021836e06d40108d4f19ee079468c4021836e06d41f181ad1a0d005e632884111560d641aa838f002e0084475857f0b2219ec2fe8587001e06d400e8225016e021c2f8865b0c0623dc0df86f09157005c01081b903760cf40da8caf044232e200bc84106122104632857f036e003c0dc80170b2206ec646833d004e31ac33d810704d222ac60d8d571a6a09346454c8d8afe16441c7867b183606dc0da8c8c908300841c88c9b1082230c30088b899471b34319855a90830d5445683591082451c460912d0fd643dc9a988ae99370e441aa81b7037216440da83a3072e51dc64d865104d6328c46382731831328e0df81b5060a19cc7d64c9b836a06dc1d185870afe17b2112cc9b044a088c7d44c9b9d0208847494c65804231946518c9a994b06dc0da8e831b9e078c73f4ca386aa328c2bf81b70b2206d433d8c3e994706dc0da8c1b1c3a08846fe81e91f45326e1ca8c65837206ec632833d036a06dc6114c65871e0d540db8591036a0e8ca3b81b5036e23ac61fcc3f18ca3f440f18e1a99330354134402180a6008489a4c899da23b5c0f58eda99033e740f58fb48de306dc0da8fa90c9b3eec0f58fa080430d5401045099c1e078c7e340218b0e15fc0db81b9036a468c2f68c81115a00847878f050c9a09cc13588c6804322b40da81b72346003c0dc80210a12077c10f82731e4239bc463864d0de114260da81b72346163479a85091e7932062bf85910cf619cc0db81b51e4a3ce40ef8f1098e748240c44c6b801e005c00e817b016e009a014c1b903760d5cac38029067931960fa81df1c11316e1ab800f037206d400e9452862f1fcc3fb87370ec6447c18b838298af574c6c88f1f03c63c32619c2f5186531062c6857f06be30f63089586986f0a3414c88c298670c6ca414c2d8a824d6418d87fc98532104051885a8dcf1b9c8a84c25844239c2610c69f1e9923ae33988ea983719cc4564c199832306a60fcc1d1e1e087c79a4c1d844a088c78248eb8ce223aa60dc1b7036a3c1c78c81df1e5530660db81b52a623c5a609c68913ad27be033806f246526b64f789a50c0226b25d7d1650031257e07f89e8924f051417c868d06da44322dcc5b9033922de29880a11f91224e29587508c573d2c7a286a11e8d17ee1b282750c55109e76a8ebf09523b4a180c8b7168e109c5d7827b0bf62dec1a0830111261fb248ec251271522de2138baf03522ae42fd8b7b06820c049ef88938eba43fc49345fb8bf64e0a444c0d7248d1c761bd80d5034517ee2fd8ab91112109c5d7871d050209d44ec80b316151c764af8bcd1782148c2138baf06ca17ec55c871d13b202cc58583430a7a4abc8ca91930eb611bc87b8bb90d9a307c06b861d08cd1c764af842711262eba2fdc09912be2f342138baf0a7e17ec45b89d905020314703871d0e06247408148b7884e2ebc4af8bcd01662c2c5e085fb04ea148c1b386d98c1223522fdc95f084e17ec28f8bc1116e27640598b0b0af2182436c8f8e916f109c5d7834712be2f3423b8c132b9a0a3458545fb968e22dc2fd89d91616257c5e68bc10a4614fc60c846f1772036460d8559099e307c5aa8c1c983f257c5e683d5183b2f2c2688bc6983703644af8bcd0a7e109c5d783670f5a43dc366861d271d30664af8bcd1782148c2138baf06860a1cae645fb884e2ebc585834312be2f3429f8367051a0e1c3b08785178211dc2fd48b792be2f345e0852319f6276423b8427175e50c4a70861d116e57341a0911316f522de06188b69827257c5e6852308ee14fc2138baf06ce33a42ad94e10f5a030c87b86cd0c3a22da251c4e1075a14a42514b55a80e119c58ac1410c3a4f8257ec3412b4125be13a87ec92bf257c5e3496b89c20eb47a9495f8a6a4ea45bd92f9260e2f2c3f58427175e248e1b494b2884f0d642138ab9178e2f04294837512462f3429a8191023e4c1c338878d1795248e2a98922928b169c8b44941a68e1e7a49ec4df10d5248e3698922926f030c0884927a5f22f1a491c39706122f1c5bd867529d9247623b8bc09227546c3d74427922a109c46dc3590a6a) (ReplayFast.packedGroup 6 0x80431b45998ed63c4c2db8767236216647c387671efe1dac78985bb07321e2a2ddc5bb1f0d1e2e3538f948ecf1d9c6f8476b8b3207dc7c347678b321bd61018f868b7720447bf45999e7616647b4928d1be216ec0fa8f128b333ddc2cc8eaf00b23cec2d48ecb01ea1d9c2e485f107920f9c21284211be23dfc01581e91e4e01e437a91a5079a48ec2354767a4e616662cc805f00d237c4337cf2703d23cea31bc16b1e9516662cc8f3a8b77105c1e145998b323c4c2dd8df1240607a479345bb884a0f0a2ccc4831e4e16ec79d859903ea37c402080888b333cec21285988b7703649eb459983ea37c2241c1df1e750016020800487673d6c1f48f76800b019420c80888003110c2fb86370b760ffc2cc839b090600048ce8d0507661dcc00280371e2619bc76582cf1f29120e2fb87670ed646943e5878b0796188424183730a4a2192408c6ad1e95113e304844e8fbf149433987df22a9068e0d281a30a0221e2405d2f914111f4e0bf859528c119161a291928b474aac3d744b18606088a13cc37304f109661b58258892731c499243e38d72124a1ddc4d1096108d600d8234867304a463f4333806e0eea18dc54f120507062d181c085a70c0452842ad86920ab2162c36b1ac909e613c864484b309ec12c42af866650ca154c01b125909be1a88d2284d3006c162424d86ce2082111cccd0ab106b64088269035a088a124c3e31d7a09347fe41ad86ae561c0dc81b50476092405981ad0b1a15fc30885fd036e09bc46388d311920d3429786c30fd643ec87b82a91e52484443d94b70eed0aa6368935311b909be0db887506f25394137864f003e30b2137cf29049a3ac2124c249035b0d5c0d64249837206d41ab823b0132561c2fe857f036e16442cb884310920d3462d8c3d10b614bc36187eb21f619cc33d824910da1cec41d83710a7e067c1268f2484931b447cb4223902206e40da82492b0e08fc878835f0132088c154826f10a50aa61118099109a09be299824ba91e1da2124c26910220ce4124831f06c206e40da823b013217f4125826f11a60d1c29786c30fee1d8c1c282f30606548c463426f8502208c1a3852f0d861fdc3b1838505e60c0ca918818849706e40da860b0b2e2132124c5fd037206d412587d30c1622a4426821f0a62092446e8597063602643d7823b06b6088c612956710f64f2446c4249837206d430582488497092c13788e111f22052137c281050620d2125c1b50372182c61e884d06b6088c125828310162452125c1b50372182c426880b119109261b2884d068a05dc2fe81b7036a1c1c13787eb0fea0bcc1c582d31252088c15482af0e9e09241258fa30c9e3e7a454c27b11a5221605085968fa709ec1498814867309a440887d3067121d62fe8053226a06dc65a8cef049e193c45f47d3813223342fe859710a602cc13e881a867320440dc81b5047620441af885306b62394a62891e84d320443e98875110a06dc00781b9036a0ce4ac3823f063e0d7c8e482688673206c0db81b9036a17f419c891b0a5e22a411d946f11fa1fac87d90f7118645d444548fd837606d436186bd069a19b489588e4915314bc19f835f0d8634f442943398b1a0ce243ac811036e21d2442c1b50372182c4568853111606dc0da831b0ffa1c6c4614875803223f43d5858d0afe189c30847d38fa62042405c34518651f4e0dc829505261f4c41a834710ea45d440547d3837206d430587d3068a21323e9c1b50372182c456887510760da418d875d0fa62212305c35f0c1521d614a81b7036a253c632831f05e60bec0f381f32b0e0e8c48a86531f45204600b88b3118209ec40888a9002e22cc456834710ea06dc1838c6598ca4f7a4a7c1b7037209ac134861d129d247648e8184987b16342bf8c3c985b3aac1278ea4985313b42b54c1b98363f540f2903e9837077c0fb8ffa92a306dc0da83d703be07d46ff40298052005a4a5d3550eb503be1a283670a7e34dc1c380ef2495242629e93c091fb0ddc01448f985320a1446648ef842a03fa475c1b7036a39fc74181e11d1523061498289116522f6273919a917322e461448af8d1223e244cc4e927f1095e7548f1b04ae3dca44bc15f02d6131a43fc3070639088e11188e48043561c63480208fa70d4c17d83848c27137cadf449186b6548a10fc21f09222134309887f05e60d142bf85910cf2225c29983850eba1c3c0c3811f0fa622f464f894a912f087c24882f32a3a21fe1b093c91181184e17988eb068a184c471836106ce4f2444c4613868a238ca62836106ce4f2443f44918922088e42683690c260c1c2998345036a0e14471826f1f921d74111831b1835184e1b4853311d64ff2248c491043e548c18f93c9118221340da88968923184c10f9523063e0d6c248952306b613a42a385870afe003c2c881b5003a1a4c98385030cf2131c05f82d702b6044a44bc533068a0e1c44b93fc8c272134a91831f06b60dfc30988ae9173027c05088b8917f06e40dd8cdf19c20cf2457c1b5115d0b4e1ad82d28fa706ec0da92228de3027c6524613836e06e430987d30de122be29991d927b6225e336875d112e0b5a38ac0d70fdd124638a955a85a706ec0da82d309220b42348c36911f9087e2c885870d2221341a281bb036a0da410f85390eb61d7487b870f21fe4cb447189290ed2)) (q (ReplayFast.packedGroup 6 0x147c282850306fe1b543b883d5288647cc3aa86510c4a47442188041078e15ec349477182f20e841cf895d0ef215149a246f789da466c28f8367068e05e41d0839f0a861e7c3ad87eb28021aac1c246a78d4e13b41ce86f70dea25741ea8f608edf0f54434476b8a6614bc42e46f798521c2c0bc83a1073e1bdc49086d1117a259c28f85350a8a1d4c4a688630fea1d9e30087068def05e437b470b82f2257437bc5450dcd110630084408deb0e6c1d086710a5646cc3bc46f187aa2d52373c52b0c6d1a9e2a183a1073a1a1c257915d0ffe565a337c6710a56126a324c12f1eb918de1cd83a1073e19c496a87a28c531dc46404623845e09a2308c36904160d0c373460da0ea39740f68ffa8bbf202c4ff45bba1f643dc48e45b78c921f449c5459980d61f5a20ec41d0b31165609883a68b23149497593528b1b0da41a395bf0a4a0e1435286ab25be56b22c3c5230b3d15fe4af8b8c89230d7c0c940f383ce380a01ec7610f0a1d6c87b83690a7a149465180f2801f003c01e4483801e1f4a001c00f000510960078882876f003c46d43a7801e0e9a1d2c00f10bd0c9e00788468553003c4164245801e20a210fc00f0f8906ee00787c08373003c12241b7801e1eda0dac00f0c5106b6007862282af003c3b740e3801e1c2a06dc00f01c502de00780da80f3003c2ef4029801e055a012c00f0b290086007860c803b003c01240178c6618f481d400f801e1bdc0108c18801f06dc0da8021074618dc2c6857f001e007400b95870ca6184200ec01d001e06d40109274801f003c0db81b500420e8c2c3857f0b220c7c19380290be2021c33c82a9187d0076472800f036e06d401083a30b0e15fc2f88087060a01e2007c1b7036a00841d18591003a06b440d800f06be0d7445988c10371003e00e8021001e06ec05b85bb036e06d401083a3003a06b440d80b7116623042c881b991ca51dc0df866f1f5102de0db81b500420e8c05b9586835b06dc0da8021074618dc00b83571882194cac3401d8042007462d8021003a1244010801d042e06b40db81b50746164447294770cde0c1437a8fac816f18dc2c3857f18690076007801d002e22cc05b881b10a60a2404f88ea804318dc2c3857f001e06e40da801d00421dac3c58c690be243c43e5821f016e120c21283a51166206c1db891b05123a3474884431d1d0e9631b878b0b0e31a43e5876b036a06e4878800f003a087c05b857f0be2120c21286f71e6a39c435383a511722692241c7cb0ed606d40dc85870c6e1e2c63490f1043e0084241800f003a02dc459881b10a60a2437844838dee1d9a10fc5870afe1e2c2f880870f96008417981130132120c2bf81b70b2206d433c8c3f0552087c2db892f1f911f2e3b5857f0b2206ec0da835d027250ea3c5c1b7036a468a3b5c30b004318dc2c3801706ae008431b838d00511d9e0db81b51e0a3c5c0f18dde831f06340c7831f0dfb14040d346f7850e06b231bc637002e085c0d68f3c8c6f3cf40d68287051209cc40d88cd06a222b444588af193a1ff487f86368deb06dc7e881e120151b962a993ee8d4f06d447b45718a8a15c2337c67311c918de971891e8bb71a3400045bb8272517a2dbc5270a5a25822ccc8f31ce5142626f8d508907213442944459a4e1fac87b938c883b1a6c47986fc87af50947f18faf03c6389a1dccc1b1e290ede4598853014e246a1d9c4812b950e663448000859f149497d92f8858f1a1c00042a98ce2247a131c77912461faa100d2df2b2d076e0df8f1082370c0c61c40f38a4a235203cc1b7036a0f5c4a8850880c7459491e403183862142016c057011a1b92000c02d1f0e0b1c7ad800107fe3dda000c031000237c2018c02d0ece3e1a000c02d1f0e03cc0008f8d00623c9c03180791f2200b47c38ce7126616c401f95571e7639ec0e691850402176c7a58f69055231846b682631d5d01e679d802d1f0e080c0f58df103b63c9a000c02d1f0e3cec10181eb03ee08046f88f271e263d2c1cc8f9500f200b47c381db1f2200047b4841d0c6d00067bb802d1f0e0b1c0008f5a80f33cec03c8df1005a1bd203cc02d1f0e01e4079cf1303ee3cea03cc079005a3e1c1638f3b040216dc7a58f7f0732057c0b2846b087213245f9407980624594793403d807a056c012811b098d00c60168f8703d63cea016c02d1e4e120c03c8df100623dfc0b5802d1e4e03cc7a5403180623b2c95282ce80633ddc03c8df1252e3da4018802d1e4e0b1c7ad90770ee6459c2229266859f3d2c16787ca80630f9c0188f130b560ecc94a8f6887670b1c1d940f383ce3cea03cc02d0cdd00c62dd802d9eee4a4403c8031005a48ec0b640799eee37c407e8f3a80634a446f8923b1dc601441638f5b080200b4765803700f21bdc8b383b91f2a00c473d94710f163c4a018c2c71eb600c463a8f12805b173c01694191be100b67bb82c71eb601d4016840124763b8c028878b1e26480c16780691f2a03cc2d080790dee459c1db8445888611147c689331cf50b1e3b58df10d4e3e1c2cc82c71e4d166679d85990d4e3e1c0ef8f13254a079c7a546a78b321a9c2b98f948d4f1a9c3b58df1084618da3b5c78b0ed51f2e3558f948f1707d479d476ba54e3c4a241c4831e251d9e1018f3a8d4f1b8c2cc46378d4e3dfa2ddc4831e4d16662cc8f3a8b6f) (q (ReplayFast.packedGroup 6 0x24ec44d8375032d128625087210aca1044ae483b7028221a425a915d0ffe06a4a1488448e4304344904565882215042a2852990d20edc44f44a1821a24840d684a10a5215040bb83a1073e14cc229875109b61ff42b2466f8bc21aba294c4a102ee57240a085330a511596acb88908a530e841cf85410f3212d2250c41112b9114e1d0839d073e150434387e888831e3c1cd83a10cdd104627484110a8e159408681ad122e14d43bd88548823104429a91f088231e84390876b08a603ac20884410a51114e1cd81ad0e421e8c3e586d10ed61e843e484410e421e843b5839b035a1e8c3e586d10f920e841cf88070c02128422583130efe32f43cf854508a51f2641b887107360e7c3e447cb9f023d748c383c11f1201042078df28f471e8439081ad10ae11043e947a18e4206b43d0841108e21cec42b8177127622441a985450f451e8639081ad0f961e8423987d3a74a251a3d0c721035a1f2c9d288368e4315ac36889590da206b449a85e10f4206b439089348f430e6c1ce881a882306b42b586d112ce21c420887d28ef724843aac4e10fa514a60868529035a0e6c1d0839f10ae2174403885508e21cec41e85450c021e82294c17702f2201c42a873b10790436294810d0ea91dbe30b89648eab253427086f48e4313844a64529835a043449a444d8e4212ac64e419789b62032086c1ad032e20ac0868197103214a43b7853510c61134413881512ba241434480d711121d542608f7e8edf20648e545298dea065e086819709c214a40d6881f035a24041b4881905fa22dc91f88568a5306b427084d50f7624fa0cbc10d035a24ec0cb882709b61eec4ae4197835a24ec0cb8819089a1dba086c10d0a52226c0d6893b09b625742a293070a3e1dc2294c1ad0a52138444845298a5215143b8441189c2251a086c8190dea226c08691d310c504362a28179035a24ec1cd83a1073a0e7c2988345089a1e7c3a888270e1a1dec3f5871b2b12061404c80c3021a01d4a058410905b19d47be444d88e61132415c6f5127520a60a0888890471a54000482187820efc00495ae9033133c37a881890373d4c7bd920b1ec1206626784e9102a25723e5c47108f2207a38ac13103751a9e1d0839f0a824b5c648444187360e7c220445387360e7c4488895107a11c422041ad8e2a114c1bf81ad0c5e206435387ca9033139c9a441ad8d4e1c544528549035a114c353889b0dea133c26a856b0aca227c28283d5010e510c32884308e2b06b406b871509ce0f543aa471588a60da40d68889028220644ae890b0dea1de434484cf0fd650e438a48198a824cb496184b4902b0da440647938cea1e4a2edc6950bb520361d0839d10191f469b3932c835b114c1d0839d035a133c27383690fa22574406c687265a15049b347d188a6133c37a44a187360e7c23c86012672349a0d6c4a108a60d1c35381ad0fa2203491f88630ef24f243fb837b109e1d8c42282fd05021fb2406d3b110791f4622986a70fa248fc3e5c89f0f96226a3e8c86910c61f2e26a86f4835b1f2c22983690d4e1f4440681ad12ba547417e890a901b0da444d951d05fa221a0d6c45306fe15ac36a81510359202e17e951c835b0f54adb917f280e1224245865123a206b41de80da8fa30da40bb83a1073e15043a894ae8f971a9c299852b0edf218c91f889a8943209c353880d0942114c37a84d51056472c0a884fb8a062312250c453099e1bd441344538f96128427d876f08a6209c3e984d5197a20aa3b7c4a10e761f2a250c4530d4e14cc3e584fb101a0e6c1d0889b0ce24b843e987f1099e1e442508087023e04a40ba83091101114e35387cb09f60e6c1cf876f101a20f429a932b22b621dc04c88950a5e4d9430487f30f06114a3b7c7cb09f60edc1bc8c5d100d18de38790f889f71f2c27d817706a618dc3b7880b0ad6472c36885030a0a1e8c2a088150fa2254c8f994430352480240accbd12d9202e26787d38a660e6c1d092e10ce246ca3b7c63706f2060c075894d01421f444b386d1297a39f231bc5330d4e0e6c1d0889b25c219c43f887910936133c2b588950da21f4445244fb8c6e0c6427d83130fa61fac87b880b076e4b3442746378d4e1dbc41e8535117a227c31b889a8edf0e741db88630ce22054373854110d21dbc27388bd215a15b428191dd23e5205626a8cbd10d1204636894bc90171a9c41e8535117a4cb444f47d38d4e1f4c971889a8fa70edc97188628fa30e6c1cf8479088118de2a0852b09aa18da3e5c7cb124a1504353888d07420e7c3e8885502ee14cc3cf87eb25c224823e8c6870a820e841ce923f099e06a425788cf22ba1ffca1447cb87aa22f4353888d0a062fc2226c39b073e4fcc298844c896b0e841ce868709691c860bc83a1073e13fc390819c8f8b1bc4061819f182a1c7c341880328ba1f061ea920d28851ede14c86f78a5e180446a46a78d4e13b40bc86f70f6e15ac368854512420e841cf852b09aa1e7c49287eb117a4b8429a88548f6f1bdc2a4854509da05e41d0839f0aca147c29a879f0ea21edc3f587fd0f821f141a68353109621c49bf8c3110891f163d18d2712cd1f06498876710a91ede4a6885d06a61e8a37bc4ed0dee15aa3d1c3a1073e14ac3c5c79f1a111dc61a3817907420e7c3cf875b0fd64f7c35594008def1a9c37b84ed2336) (ReplayFast.packedGroup 6 0x244c2ad484b8e1e43d2424c689160d211e52c835317ca14f43f4465d840a3832081c1030cba113441e80ff108b2e6ca71483d907a1132421c3510ee120f634a80010f461e9446b90fb0e3e1eb44018587267e2ef23d2c6892bc51976226865d23821e9407f8c0514ee44645cf47a5889a0de4879869500021e943e6c68917791e963d2870f21fe43e43e5465d889a041432e87cd163a2ffc41dc351106f14f43b847cd8a4a11dcab487ad0f5e43dc87f936526a62c1a04fc09f0146028450f409f963a027c5354103889a2f945a78bd90a4a11dc08186f31581040e2268be5169e040c3db8a5882074e7c58884770a4a54e42ae87af0f6643fc381915517064e0ca278099015a040c0dc80c3248d1bce29f86f311ad1ede87c870f0f4b1ebc2c3465d86f217fc0ab4621827205c2303c6010c062c722ffc137016a0f3a2dfc54506ce1edc297834711aa4ff41c386070bfe1d6c87b9359271616fc32e86210f9a1e9241ac11d003903063ae8e6114e100b6060802c81f3030407c4575818215d2003c0c1000d1e9606087a48f4f03043d346e981821ba240dc36510351a6e0e88e64883b107434d46379b06505438d8637180d20c65b5947f16b9201e3688379297a287c9cf88068c8f33d406188070623187c3008479050a440c3238311061a4422137c277041609ba40ecadf15a2207454c482b81f6398a413d2a90dc641aa40fc6891755207629794c0855b43fca7a91a909ea0ab220ac53d082a186240dc363168520661a887e8902b10ec8a9480d851a569a403c1a9146104161cc8bc88203041412881008fd31dc45ef47d3901e03bc07680fb29c11f46146952c8f97455451f47c9a2861eba3e0c67317251e8e3448ab48f431494373479983a2400a08dc673023501b69c981d500da49723bfd0f727f51bf6a279113270604e428180ad03721bf4194811d03751dee971913d26a5179e0e882fb04f63f1a01ec283007a179a3b8d2e322c224f23b5d4870e1e1ebc49e47558c6a50c23a8c6a50ab11c863ad87ad0fd60e144f886ab2a5d0b961ba817921f643dc172874e8e170d1c96690ef2901049e3bb812703091b36299870d0fd6252438345b3841a14368bd932689ff1b4479e444d93aa0e6634a8398882300f49ed438b998632aa093c0c10ce6015c89693050fea0454093838b02921da4929870887430e9ca85439f8e1a1eb43f587692816156a177c5b3077d0436267850c81830bbc086853d0182149c1d0839f27a605dc90c84cf0e361ff42088cbd089a0e769c581850eee327430e86cc85df0bbc27f810d0a7a030429383a1073e4f4c0bb9219099e1c6c3fe888d27160e740c28777193a187449286cd81860504341850c89ff043429e80c10a4e0e841cf93d302ee48643ae87fd0d990bbe177810d0a7a030429383a1073e4f4c0bb92190eba1ff427f86cd868a0da4ad686a78d4a0e1227fc10d0a7a030429383a1073e4f4c3d7855b02ee486426787fd11f620741b786a708fa2494159891685df043429e80c10a4e0e841cf93d305de1c5c3fe85511112035c62e83610d9a1874234843b0372020408580990162562420d88b485df0304086852702ee0e841cf853d09fd043608682ef1256030438585450a82228c4b487bb035620c446f828101fe5154478470b821a244408682ef1256030417e868911da4d62177c10d05de258a37ac3671f9112d61b294c687371a7436042ef8ce203041a98533021a0e6c1d09305298a4b8c08f88f10fe20c2407f87911062126c26784e116a6250a060c10d05de12d4451886f0182258c33884d50a5625a49e4813d0dea0d841bd88311256244446f82fd050230e225ac2ef021a03042a286f5125612d43b846f585de043406083a1073e258c26a8969197a228c0bc854511261ff499f89108a1b143468d456587c256da269c53f0a4a0d1c1b3855b070e03d40cf444d89be226a177c0c105de104626c8410873b0e841cf817925ae0e7220ac69d0d95104626f895c873b0dd422642ef8182137c1774319811e05bc9f6803b00390c4e09c8e1f27060e9c0a9807b02dd04f609e93cb026e04c406542ef8a7a149408683a1073e0bbc49086d70b1a33ac9d742ef87420e7c65e889b02f21d443fe933f12090ace36586cd0d0618743e040c18632134c06082ee835b0d7c987413d82a24f249e5818f06520c7c068819126f20e9a060c4110a4a14f41cd83a1073a0e7c2b281ad2432156418987af21fe1b046608cd1198e10549da83c3195a1b8c0608c8f0566220206dc13d01b506b637a85250a7a06b237ad5bf12411b9e6508558882314f4208895c835b06b42ac42ef86320bba1d2c3e124590bbe086896905de32f4451854502f2043437389628183153c1cd839d01820de41e7808f034e0e940238f53097a3d3a2b2c3a1073e05e429f92188a53122c0aa813524b5134e086886f09a6043443793cf109d134e290886285df0434177896286330c640868525096b14bc4ab41a38346032e06880cb003912861bc815688a7149460f915488830de437e925e882306b443542ef821a1bd449541ad88821eba0cbc1d105dd04360cb852b021a065c20881ad08a624fc27087550e1614a2229c19709aa0c662298319101904360cb8411021a06b41d0839d122e2494269854111f60dbc34787d0832f10444ae84a1035a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdd41f086470c2611f423b84eb179d0556420835f006a14fc0aa84b70a3e1484291849103222e44056813106820c0ca65801d28c61d6c0a9861d21f643dc0c28c9d01861a0c1d244b7806a05541ba853f0aa61b5c30b8f970a9a1854267930d0ab255b4715933301861ee4341861d02821d8c91684b70d06308434f889729a20e2230ac84106ea14fc7c086150f5a55a43e295748c2b153429f8cb30c2a140c24583e10cc918de341861d018648b2309c4c90d063054061940682ab149442083750aa61b5c0aa88d7030a1ddc30980c30282083440a8637099e55b471586830c3a48b41f084b7003a04c408e832922e118de7c086f10df1184e2928b2f169a20dc5a541558e3643ec87f87ad0b0e2f5c97c8b7e828f0caca2884ba816f153c1bd9105034e055405b404f89be2afa01ac6371082060c2a984a5107a211c30981391c3e4e0c36b8ecd015a007402781531dca04540a387090e0a04b40158035006e37cc78a8f5d00fe0f0a309c6131549211e31b883d0a7a2afc55e8a9f0a4211dc3b8830d0c8d20f641e94cb0ec21e14ae88587159d14a629293c906c24f2c0a8854f108214a488981392706140c0568319003a133c035906f2ad920f62928abf157a20de97c91610b3d20c626f8980905b1a24162482787c2132240ec46f2321203e2c88ab2900f053400e47d1815a08ea3e5c3dd08551f064e387a78b22274a3b7c14d026205c238ac4eb003a109498a470ba3d2054c8bf4665803a02b424846478a9a14f442091131c3e4e0c28180ad003a054c1f084cd0f8256da31bc8410b7f4f2419493cb02a203740dd871527350bb634482ed26a516de1b880c50a1115f634f8f7488ab115463e4451816a007216dc4df16450a163c2893c82930524003c2db000d04161b4852711a103961298812813f027c2268285020a027c22680e50d2a11441bb881100020a5c1ccc6891795039604f844d05260392146ca0b0a8a0a32072c0e5073229642be85b7158115f60d4839881cb0e6408280e5013e15f422645b78b6e1ff499f8baa8b6f43fc8a1912d06b62e0a2bec293052e2f9a27fc29d05f20ae21ccc09f089a1a541cc800105021e92082c44d013e0414142c69500020a244244105850a027c226810509fe09f45b481a910bd13fe082828506ae1134228937f035214f43d3847710b9114604f8451089911e629f852506ea51ac3b480fb01da5632228c695000209f43d24105820a0a142ff84a1089a20f49bf84150c2e1a5400087cd08ee3dd2146c70b14990a1604f844d05260a34142844d10aa2f92146c09f089a0a4c146844d17ca2d3c56088d721f61eb45f28ac10a7e113429293890ab50a1604f844d0526113404f884f05090a3604f844d08a211e427f940d0afa0a3450f8b290f6e2c722becb1114b2327c5ec44ff908e0a045188b690f6e2d7223cc1a9013e113423c834705022da441b8b6288f3113404f87d10ede2c42228c44d013e06a4142c285169e0a645b5428585020a145f340e58042189c072938e83130d2c0c440ef81de203a060c4df1059027e060809f26fe215a0abc6950f4a0002081c29d0571027e08180c109fe15f4226809f0b7e16dc23c8b5d0c6e2b4204fc0c102060de467a94d7013e2dac5e5868927262a5204fc0c106f215f40c194d70a6611340ab809f0af2181c7c687a508a21f320abc44d0206030467a80c30afa4e4ca24835706f2535c2a581570cca542420a86170c8e011461f4647882a185c88587eb21ee191c05083110f4a3a8a332d41d0181191e5ae8fab177916fe5b5863715bd16de1a985b7282a20c22dbca9926ae2b422bec0c10afa06a44318a0b14d614bc1ba854526fe1f2c3f590f7257e1b2a2bec103018211342df857d146229ac50580c50c8e0c442768a7914c61b44a7b457d820603049d48617089a4b4409b92b701324ea420a886b0a6a4bdc40e8267078215f46038c0d17f611cc1d6908c8afb15142be8b5d17da187c2f0847f0b6d15f630084790afa44042f08b568c8f0c449d28a788b7f0edc53588070c8e29e2060c44d104e199441381030182113412381a906d216fc9d4886b082a4ff2413c0c1089a2f644138a5903522b0487c854510a61c32413c103089a14d49d48b830ce6466c9d48bd909da2f7c30b8bd3075a11cc413908c8b7f219c50585bf14d503062268399018219961b4853324c221a2060c399068e040c1b480c1089a4ea44328369082a4ff42958ad70cca2d8a432c369089a4ea4435886d02362192436c53510820d7c010819100261c52435c52b0a5e2ffa1ccc3991755030652682fd01820e0a434d3fd0ce22ffa432cb3517264e7c57c486382064ea442bc6171e72105633986711731040e20a8103089a03fc5cf93db0eba43fc97c8c0a882b040c1b4841490830d7ca864415868e0e1c3ad90f7082a21023e0c683099e22ea3b7cbe50dfa2eac2c88b828207040c42b844d0f821dba42fca7704c22b723e0c7c108992176535826115a11e9e29287a70f92156a3e0d37f29c63cbc23b87c08edf03fc3b78b9e90b714fc42147a78a4a282c8b787ca8dd31ba43d34857889a040c5f2884f10ab2f6423b88551622213429f81a91581215623b8525281a2b0429f855b0f5a214e87b92cd1755213e5f2844d17ce12045ec81a90c022b0429f8cab0f661bbc98e484d8a4a) (ReplayFast.packedGroup 6 0x137c01a80292aca4f3c4e640b989be2f8a05bc47504b9022e9df807880b32ea45d383ad174900d605b8059006a558c106862701720f542338e1f0116038a05cc0292ac603ecab284d30595016601a80b72ac6083412380fb06b60a9c01484a510e20f9c1ea8f6b07961dcc3ba87230e02022c02c80b91266037c70f84eb084a1144a9e40b9842e3c5411d81c10c91022e79e81c30bf23c540fa8df280b30d6c11e8241250a070c05c8eb10116016406444d3899e55bc7bc40b789a6133c01480fb2aca02da2aec15f1be5134e2ae86832ac63e0401480fb006a549c1ea84d301de0bcc0a893cb064e05c22aed5631f0203eca9383d50992054407744d3906223b4ad64481939e11bc4e840fb81f600d41ad848109a61f2429387d30b3e149c567853d06d231f48a184cf09ba1ff41598ac68aab13dc49e44818902503407dc4d301f60d141b483870502149c2aa847712121bea2aad481167d03ee2a986d709a6149c3ae870f2b121d843c280fb2ad112060d484d3068a0da424087b90ec60e1c1c2829905020bf45a3448189a60d1429384810aaa31f2240c4d3068a149c3ad90f72ba2157424082992b4915769a98bc68aab20dc1c3836306ca137c5a044d38052157429284d30f5e43fc3d690fb006a1a9c1ea85550db608343138467250a17f4a7a46db8dc24f3c38545558aa600a42aa86da8e17280446b8a268dc3137c50488d7145d1a9e01493292b7d157601484d30f721d8c3d790ff035215722e0ca2f0f0e289a2c3c15110d115766a18779145d1556240847714dd134e29280292ad211dcae88a6889230a0441c43cda5c2137c64b43a582522272077c54d099e52a442a8b150c2500d630b95631f2e46e4ab18617005200d47cb865d01de3de423b83a509be15521d2c525159e161c26940ef81de3de2158c4eb0e1500d629282b1006a1d743d7853d09221562158d5630c2e0f341d2956300520ac42aac4eb1f010ac62678f7908ee155426f836909a629a415882b2874b558c30b83a5079b19747cb43a5874a503401485250d4e0f342ae87af0f7243fc3b1883c879b0f342e046a78a4a55d4271834710ca455c1e686a681df11f407786e089a72e443db8a3c88f311dc37940ef868e0da429e80ef09a653143e18aa108f20e1a269ca3909a62812077ca61159211e407746e197a2294ca628b7c8b83350c9cb43cd8a7a14943b087850ab6167c23e8a5f06a61f0c5f543cb879a41dc1e580591e52170475887e11f250e96370885309d649f44318f81074a52a2431c15109d621a2429c0290dc25594a93886710a6218c29f855890cf1b84a9380292aca06ac43380350eba1ebc2ae847b139626f44f18365294121d622b84b890e327ac7bc486792fa279ca6289c28dc3219c267927d0a4a185c7cb865d1312185c7cb84eb1842133c17986e110e211f47bc4871971e19d45fb486f90de21c41f68c5e90e33d8c2038de490df3d3c7aa83fb1bc521b634f90d08db71b6c7bc40fb81f63cf2435c041009605ba433d27d10cd21a6462848907aa13248a0917e90cf3e041858f4d0d4a1aac7cc93cd1f2d219629e9157188d218e4b9898b298a265242fc431085621762d483c690af0d9ca504855899e1c2ca9348538a4a1ebc01ad0ff006a46e4a00419586be055425d81370329213e7118fdb03d2401a37fc53f0dfd1c2e1ea870a906f0a641408836908f137c5a6483da80245541a3867129022dd232ec6730ce22e02294c48108ee2f7210fc4df13a5036e4ca92f9131500d64ef92f9138100a601480350a4a549c05b4029806a036c014821e874b137c4ef8c25138d00a61ea80db005200d49e584eb0a521a0c9f1921d074914a6a5491f50282184a248c4df0b1a277a06dc03500524f2c29e84eb0aa61b5c29285590f5a1ebc87d90f721fe02d464e87770d0605049f181ed074a185c06d43a586be04e470f83a483db140c94d40b78a7a15643dc8763279e16344e640298186154c36b8035005207b405b402987aa00a2165d5271f0107b601a85252a4e14a429e85590f5a1ebc87d90ff030a02d64ca8779131d00a601480b5006a07b410fc4df0f8107b630b85530dae036e8dc90de816b00a42a986d7270602b405a81ed1c3e114418c40298aa61b5c01a8029016f185c24840298186133c01a852501b600a405a80ad0aa61b5c1af81ed032202dc281850120dd00a601a814100524eecadf898e816f197405b883c83db087c02f80691be63ca40f68f4d0596078c78a40db81b6185c2a986d7006a12468dc8f9681b70d7c0c680350a4a133c06184910a06140406d853d0ab21ee43b1883d0d0613340a093bb0b1a263a41ec53d0ab21eb497683751312263a06dc13501b519764c492ad136510bea4a9289085d03d632e860c81db20f407a80ed1d4120f66b4902c893f19c424f483789be2d9a40ac36906e6547a014c0ad0051201e22e95b68e13144ca214029816a00a2378c505012d199622e84cc8c8f11b4adb4615815a1142269d2f90fd61fd43fb90fb0f0a1d8c269458786d214f41a083032996088c2dc8761099e137c27181410f0a184c2c383d517d512de1a094dc88a3054c40343a5832a05560568450806b00d429f8553108205548898e1f27061b5c29285010a0a02b400e83a507c218549dc84cf18d90e964208e1f270602b400e81530a4a)) (q (ReplayFast.packedGroup 6 0x536ca65488da7d24d6236cc36504ea14bc36c443b887611a2063c777030a327408a80c70d120522445c4e727e9039634480e485870b0ca3944cba10e42e42028e46884f132c21384951dd212ac80d48879d82125479848839f12190c7bc43d988661734215423184620f62440c27f058903e608a80f88fbf1a343ef487d81ae48da43dc3ad1db121e618686fa8ea74d1c3a9487786620c8c16a487190ca027a434c68f2ad9219e31286588e43324439040d581aa515c38e48658d2a0b1a03ec0d300f91c86a148a8e8d9b1a1c956458d8eb61b34957439b868e0da429e95bf0b1a1c843ae90f721fe0e6cad6486392965202093c343068a286a076d12d0fd643ec09340e781ce03b242ac4771019213e2a994cc80fb01f4088484d88ee2132305d0f721f61ddc461814127c910ee08781110876213a134c20d0c1602cc134485381b2189c9c7439f86a6148c1cf484f807602fa12dc36b04b5212e1a8877a84b7074412d483d845a02641e7483989be00ca41bc2ff032d20c613994fc8c170d64059860b26420f3a415c273221d209e1b995168fa7200c15947c98ee227b22aec5230ab91f0e3388a1c8eeb030c0a094648ee7183c6bb472380662a3a38cd0251fde079c82f4709a5c62b3a1f3c65107cd025e25d80968aeb05fca7842ed86de0bb21d0c00d074100de01b921e80b7016c2ba42cb8c820b2a310c3090c411c0626889068bb712942ed46f18a6a099a2d0c01f013d0cce2d08332810703ac0414269a26e08341bb946106ae09a2374c303222d0c5e1a183168d730d1447145b986ce16e22bac5c50ae90b361b982cc8c53007c4d246138a4a0ec61a38222821b14fc3fe871b0f5e32749c58777030a1564341861d0282030c08643af87620ebc37445f98b7640b22c4c1150059157642693650c1213e495e40ef841603ba26bc2fd26a643bc112c34312dd03ee012810e81df0d3c0bb829d044900ce29e84d68053441419586f110f9007e014801f00664c5a049c377041a1594adb84d3284100ce0148033003e154c04940db841a1c648b640938126189c07d91d68127014c380946080cf43fc35c401f8052007c61d8067005232f429e801f0a4a185c07785590f5a1ebc87b90ff01b6327434491b901250ac61b78628803f00a42ae8357197a007c329858921e60cac11e86510a9a085415895411aba56e22c4c55d003e19440148067197a149430b854d01de0ac48dc956f1ee9007e014855d003e43cc1958067197a149410a80ef0bf2565430983e107aa022200fc02906ae019c65e853d0a4a1c241c8836101de15643d687af21f643fc06d819f1c56184c9e7861d0b12007c4d847098052019c65e80ef28121c8a077d52901dd18de1a987708c270dd40148cbd00ce149407793331c5655b46a881410c6d172667890d68abb149401480332812019c7948cbd0b920f5427587091f023e24a5481ef03e2184c2ae8f4c8b9317cca938f890bc61722391c64902d60042384c4eb07aa15348f087090e170b8c26146ff8a7e1dc2334c6691e111ae698d884a816f148c05b462986e626c2306c61f136d17269e789d8812726c42dd904880cf00a403393170125093e10181e91ff5092631f90c8833709240cd40938052019c0498f931e7a0d5c1ca837906c21534a048f29049e534c06195810b920ac49cb45c9aad21bfc3d69355151d122635c80790f550f6e24484c883830f6c2f640df88a2037a049c60d00ce00a41ab8cbd2aa2172402f91bb23b6024c0e08c3b03991726014860d197a554422f85c909d618a4218952127e9172601480670c1a32f41ab870b0b9249ac2f886a70b5608f46cf832b22d51c2e30687e1002119a6a36870a8127024c334462989d618a21c9c7ab06ae35841c9470b9f960794812460d80ce5352076c0ed0c1a20ac75c40678052019c041855301f61c2a38cc1cd0c9e08f207dc357226e4dfc106837701f615343698627003245946dc84cd02c6130a385d1d70e321754a0c8dd08107014c04187018bfa315236dc671154909a6134823a8d4f1694a4543db87b6172c264462d8662047425d4629886210ac2d491ac80cf019c0148629006618b402f86da8c5b00a401986292726019c00886510c5918a603383d500521a9c8ff8d8b1ba218a492f815b01bd1b6e2a68357197a0ac4327944a8c5b153465e82b080cf00a431686db06ae154c36988ef230632f48ed955100d201ac03380110ca25254380917f0ada50b40b4925e8e03194ca4a91cc8dc315ec8a4462d80520d5c6e88d8b00760224009806100ca48cca03862d29851b6e65e94348d8b1a8c000448989121a4a353c3d5246503c67568f3901e237ba334d1db047518a62a684650876530a12ec6291f4e3f340f2902e8483526412041ff909e55c40ff825c81e703cc70946499ef63c740f58f308c1b03b475d45ef8082473a07ac60d01ea389c0f88fe28b6308341ab932322b1167e2bb92708a2b145c07d44d388be2eba24ccc7b1efa12647a943e7a3c617ba1e5d029059642fc31c90c6859718d431f90c08423084411f425d83ce381210bc4bd246507d670a8e0503d6391a0e1d1db00ce209a0e0c2410b6208ea07dc5150cd20cf204bc01d02aa025a06fc4eb118903269b986c4806b103c2018e28805300d401485252ac600d47bc847717ae1e1c5d3402993be) (ReplayFast.packedGroup 6 0x23b2084c0670a4a02ec54681bb030e2cb41b680b30a32042459980c30a11026e49e87ad0f5e43ec38793cf0eee061402b809a830f019c0c38ae28377019c4d781bb15c6168405d8067151a22c459841bb80ce061e05d8a8d0a7e0d4447641578c7619044864123a1e60ca418483551909019e09180bb030e0e8429f830906aa14940ab8c710b820d4c033841a82af14fc184835521e6055c19483cf03760d4c64a841b8ee21ff499f8b40879f0c241aa8139079e234c05480af08a10e8637e80bb0246061c29f83a115d624f43d690f7267e2b921d0c53f06a21dc44dc818b909a2d6a0c3c30906aa061c4008a7d18e22a3c4fe80670ffa4d4a0c3c801103d048e292839b108e02ec091853f0a4a15643d790ff0ba6062c5a68c710b4226cc1d08b4a8247203454840f980ae03e40c3409b869e106c04d8187005e048a41bc6350b85207e37e8a7c90030d4429e8771152d1bf600f81568ba728a49708b4c83172a4429f818a835b14942e9418b969a3efc3b840bb901a062c05d873b034606b205dc18b101a02ec37e8b2e817702ec37eccbd02ad02ee29e89b3169611dc29180bb003e027c26c85570f5a1ebc87b870f0dfa4cb443c8a28817714f44d98b4b08ee2b9c9e180bb145106ee508883b145d06b6573853d06a21dc45a6418b8376068c0dd873b037606b44068af3005228dc293834f16fe029c3dd8b830d0e50a43fe870f0316047c5b786950616541c62241bb837611062d0801f10c906ee0dd81ad101a270465e844d088250a43fe90ff133a25dc1a792e3138d110665e844d138e1364290868728521ff43ff878f22ba2e240a08441023e127a0ddc801197a06ea400c1ad101a2dfc2918477170220e45b7474d89be2e020ddc09f09b206ea365c3a3250650aa21fc68d05fe065c3a686b4835b20340d6873b0f7622240a0822106e614f436587ff0e8e457421f8b89106e2ea221fc83717550886343881e835b203421f8221197a06b2110c43f0a4e0dcc110801f11c108861108801013e1a1c34a89cd13ee500c54a48019342082c1b993cb018627349a989f726ee2002110c43f06e608843cc85a084430dcc21f8221013e1e66293883c8443054421f855313ee1b5ca048eef04423f540e88ba884430dcc29e852728123f543cc82e704411e6657f84df278910fea24843e8d9b137c52b443f887e1b3400f8a590d0e154c36b9403148a1a543cc46cd942e0d4452b877b148910fe37e80bb8aa61b5c438938301764f2c2df91f7008a27dc0ea8e1c874311dc21f41bb8d0e149495641ad813e136429386cc829f0bf4475402981ae154462e8889063e052c0a783a7074200a40dd4097835a33ec42081310a0a025a085cc5d06562224085934b11a9163687b858c91e7136426f8a7091e31a1c1cc4199868609d40cc48ef899e0692068d113270602bc05480d0834b069409d81a502a202040b748ed8ee22cca475c68d186d2396293839a8c8b55943229193068625d2471c4d9013d21562928a6910aa2872470c09f107b559ca5987ac901b14941cd468f8d1e32449618b888e8332444e943658a7a0a041b283432af220348c9875b08ee134487b8c9117751916293864485570d2408f82ab1079087614e83490eba08743a094d891bf249c3a686b291bb0d64a8a421d8eb61d743a790ff043920d6040816510690aee369822883e34be433b81290575078e0f18dfb1f7607c47d04661806a19820fec00d001205620f1c1e303ca07f470441e39ff2078c72c403591ba00d426548dd87fa10242058e2c91b7391caa483f71c6d19863308e4491b32e6c83c48d7841e007245ec8bd052a09ec5b648bd96a209fc5f441b581b206d413647cb80f613ac3e5473f86821a24a6c873f26b113362a684510999220670f88bd00f6009239ec8010e7a1ffc3a38880917b02ac70f8451281222f4012482d9f5609fc4164501810e044a0d2d3cb1c3e032a068c1b90a0614040d381a50652034406582a90239235604081b891a7321c0b640238c4e008a066c0cd27a123467ea922b2095094e1298538874b14b41d248958692225411248cf92aa17ca0a4c8270ff9048e0918148919b13ac21540e1810e0382464c68725ba50a23bfc695237a0002249c20d09250ab61a382f5055a45420d1c77f01ae02c4040810881ab083406a40978166032c0d1814f012d231609888c4918f02cc1af818d0262210428c88c58212083c069801c918703644aa477f98ba2224195814b029e06e4012934a85d30da4174460b8efe182a0e0c1c10be523063c8833917c103561bd80d4917f01ec00e48bd81a601ca099c13302760072107c20f269506ce2759464836306c40d9874e91770be4a7948b98a821a1c9af915f25c522d6339834d04011e5e2a086870f2e4d7a416c61f105922ce1ea856d1179127e243849e8f17121c3c5480990124cb2457c88901ae27bc456d237248248ca454c0252516044a43fc27b10fd2296a2693649147139c214466fab2e1a1c26d87ff0dda19ba3a9c1790a861354243875290b3216499f46e986ce05e414e86e8905b200439e87ff0e8e20b244fc59908d1226e36894be832709643ad836504f6064a1c0c5cb1af617c20c9c2fb0701031ea1480c6826b0d7468f8135074e064a44ac2270eb51f963f2936491270d0c9a8461184ea0bd414e86109123))) (q (q (ReplayFast.packedGroup 6 0x14f40d4937f01eb2afc4218a8280a306a407a805129520d9c29f84cf068e4e44a938287070e1d6c87d855f033e0504061946511c501460288525060e081207ac11501ea136404f853f05260d9c6748347070e1d6c87d855f033e050406184cf28ca55d208ac0f506fe06a409640f580a20a4c0d6405186fe06a4a538618805700ac07a830905e606a402884cf022a04e4889816f0a0a147c0a0812d0a7e06cc1d886f90ba6146c2948627288506ce29f83470b7104b69bd804f0a121efca544115822a14fc028802b01ea0c241798553025a174c2da93ee825b14fc267834706ce557c2dc875b0eba050487d870f02de067c08f80c321da5194994411580a203d418482f303521194949804f0a1221cca544051805603d418482f30352154c028853f022a444c28f85590f5e43fc10286d71be63e04275824d00ee4c640d9411580a214fc07a830905e614942ac87b90ec6557c9e7953e80a303d418482f30352529c028938301320454541898f157a11dc2ae41158a4a11541c4405181ea0c240d482f30a7a529c23285590f721d8c1c484f080570a9c07a8309013e06a412385530dae1a546f9800109b20bcc7c0816302d23b94766811500a212b40158f6b22ca3ca417385c503a61c9c382812d0a4e07e2278ca832aa6263a1dacba90a42088462643b189be2ea2102c53f06ce0ec20fcc53b03f215643d687af21f643fc695820517520ed457f420586ce184a0fcd4a70a4a15643d787b921fe1d8c9ed84f081eb154c2ec81f902ea04ec0b98df31e9a03d410285c28bf345948c285cf0861176666986d688f3459423c918486674154256906683f3133c0d48cd30aa61b5c6f98f4d155a07e40b681410665170e91d8f88866714941ba933283f304ec10281f91f124a3c78a424d8f5a1ee487b876326a62abc5808ba5049a273a01bc11506661db401b45bb89be2f5a2dac2890526137c58745a180023b7c2568f5e89e32a0c1a892e3157d11e62ec84c8889f4f3c58543dba83604421ebc3f521550e7e29286eb234d093ea2c824f1b3640fa187c4a510c903d607a928f07ad0b1681882c50c6a18e486942c5a1b618fc86a42a9a75a292a14dc3db09890956106835b15d108b629285e304fe136429d868d05fe1ad43ed87dd0fc61ce43a290ff0f0a0b1498885570c660c3c361412395b61214544407389e203e200fc01f00e60d5405d81230b420c2437e85250a7a1a541c8800106520d843d192bf192a1c6c3d7819d033e15640a080c3099e05cc087817100f602ac1544123803e01cc34a80011092048c95f8c9f0f9904062f185b4803f01cc14d810901761bcc080801f1876113c184835507220ca41d3853f0a4608b412a839f192a43dc2dd87af193a1d447954255942a1e1c50e422d8416327c9b283510c121fac17285c309be292a00fc0bb02120404116801f06e214fc29184790bf225d41a9839f21f643dc0cf88ab04aa0b944cf45f9803e148c23c853f193e17e2116c01f021202ec080852308f208b49c8958e845b042405d81012706026409c837102f20c241aa820b26ca0d44304822c82030c240808c3b0f66113e70f8215010201ec22747b3874e16dc64f83530e072a043bd8a888b6f27ec504884b1401040600f81010b6e327c3db89868203007c184911302724e0c04c92790f921eb43d787b321ee43fc381956b08ee0dcc455861d020201d40ba816d097a3ada3e4c5232ad211dc29e94a90ab11bce03983090aa60bc2314d0ff021916de4b9939f13f50a6e039830905360d542db83a721e60ca42928629192a0432314ca690f0e29222dbc109053618a4292853f0b6e1bcc1a987c88c5314fc889851f0de61f241a886288de70dc429f8e070de651f438f9575099e1f4a2dbc52512fe16dc53445f98bf226023f4c4df0eeb138c5fb43a79c3e04e49c180a9015e0e9c228807b02d918de07c819c8bf3210c4ba429b81760a6a2dad13f0909168e29e847d06a2168c8c843cf810222fa14dc52515624dec9e74003800605ca116c7eb0fe61d3c39b829b259e08b20c3c2e50fd501ce2da858f00e602ec560853f079e027c63881868b6b01cc05d8ad117b214fc1a3877117fd113e44088d680e701cc227858f8a460e6a227c44f00e614fc08483710b1e133c3e284df09c62faa1e6c3530a7e3544999855922c603e20d9c35d027206342928e1f17ae277426f8671062631c41d384eb161a01ec0a98bcf08c205b43f882f30dda179435b40738212113c039852506e214fc2fc81b3099e1be426f8a57073e43ec0cf8775033906ce1b8853f02f235449998559018605043d687af0e1e06cc1a983cd0f0203e20d9c553036616d452945f997ae18dc52a45b58dae11bc2fc40738a4a16d423c80730dfb31c42d0407386e214fc70f85d306264e0c26783a71aa201ec0a980c3281201ca2e9c9a11086277a2dac5250a7e2f5c26f877128fa0d444ee8c711619113e40680bb157a04242e9844f14062af455f804f079b4b843f887910ce20d4c29183cd0ee216d4973444f862631c49c184eb157e2a0c04c8abb08de0eb422745d3803e4ef44c743cf879e29622e0c20b04e64dd22c7c525068e106a284c4df1511119629385211411106e1b8858e879f0d4c3f443a1868e1dc453a41bb819e11920c3c8191621042605d8067151a14fc0848a2506a6) (ReplayFast.packedGroup 6 0x156c3d690f705650bb615484cf031600ac2a995390df20bb404386170cba3e5c30486dd1f16194ca6442b18a7e1b9a154c18b005200ac29282ed0c2e19747be82b109d60aa417ac53f05e90aa61548aba8563062c176852500520ac417ac9130ab10bb60c5802900562af45bf8bd705d314fc1a4877085534d943f987830fea1e1430482a908de465c29f8abe85bb19d417c88de85670dd415942db8c4e5102158c53b0a7e2b02142c349037e4daa0c5c18b050a309401583470a7e1dc457b418b850a00a454385230a1200ac0c58a7e850b163c14242a988de148c1d6881d09f2112a142c02b00520a1429f8343184a1dc45c8428595460a062c88ab084bf1dc45cc412d8a4a04b2126c9190e01048e01584850d82048c33b8aaa8447524c386421f953e531455f420595561614084410da76e4f14387810d11c50766255809e835b054c2b2418f89b22e620c5c3410a7a0da42584129827e05fc91440f584ea2bf2077c2f9053a0bb2022c21b177500a601480f5035202ec292818b0a7a011465e809f01de11dc0ec40ef8b222eea022c0f5035203bc014818b0056185c05d85530dae04a404f81510089062e3d380ba825303d40d4853d031602ec0c78b0f160a0d1c1408128831f14941b2939f17ad062e0c58aea81eb00a4077802b0aa606a405d80f5013e32f40a886170dae01162df8137031e01143404105801a04dc18c818e81eb02ec07a810508ee052697c87eb21ee3244a148b3e820b134429e82ce81eb0ac407a8c910ffe1bb40824029805203ba085d4870e1e1ebc26f85550f25041633a821e81df042c0d68149197a06a405d834b01de14f40828b0f169a4f1c9e193c506e61c3423e84cf21ee0acc5e841058a7a149c1b4810515d61244140875b27d6464c87b847d099e0acc58b40ef8352052465e810b01de26e44d389df06e655e413a853d0eb6191487b84cf0566549a0a4c1ad021603bc0a4809f040a176c58242058a7a097a0a4c1a9017606b40bb810b01de26e42268149134d06b608580ef130206b465e885514ad06b608580ef130228740158a3d14e206a45178277149632443fe8cb7104d042e085853d0ed606b2085c10b040a32f452286cd2ab908162a8810b03521484077853d040a0de447981a70ab205043d690f70f2a027c64882a8840b1484522809f102a1344434410b8a7a06a405d836906820dfc077810b2aee0e1c142876082170da4102809f0a4225e429e84b702161d6c26784dd21ee0acc4be42058a4214ec268810b86820dfc8c982232aee0bd44bc40ef821606a4077873b0f7605dc05d820517862c8c5b1861117bd08160bb820503322c145a085fb1775066664890ef096d042e0d480bb01de292c08587bb14e1042e64888050ec612dc0cc40ef8a4206a405d810b290e0d2c386870f21ee1d743d780ef0e0202ec290824d27920d840a893cb070a0bcc29e935918fa1a0c267831b02e60204065424d896e2d0cabc8b0682171cec0d487bb021629645188a1f09ae293210dc4d9043508160d48b4d17520814a1b41998e76295a094c2f505d103be39d802b025206640d48c5d0f760d845ec8b11169e03bc5d54199817606ac5c1412982ee14ec2688487035a04a444481410d1e2e9c57f92cb0e1a1c44387879f0f221ebc21e8556821706b406b8c5d11120d840a0824d0e62042c04c868f142a289c52281bf0331093687b879511560eec30e92728293274c0a48740843f0be4359421b85f21f7a102cb0f104e2ea20d9c145087d04061458100835b06a405d41578ce2080208ad33f148903d64cf880913a1019e0a2868e80570a9c01580bb003e14ec07a8525094a479c033855881f3282442189fa81eb149407a40678f5a43dca14806681eb0a9c015801f00ce0dc441e40b98f5a1ebc87b90ff26ca2ac46488ad08057203408a80f5005602e424e9112817303d40ab80f906ea02e49bf95392226147c26c8695000256c41cc40b982ae03e426780f503060c4c05c8343035a14842918863177506b61ba853f10c60b4c318821e8173055c26780f5062603e429f937f01720ecc2e940f9899e03d407c83130055055e07a81570a7e14942ac87ad0f5e43dc87f8485259a0c020abd37f02ae14941b38e2b089e06b41a3883682af14947e940f989b20b6a07ac1a90a4a03d407c937f07362a0a07cc0f50a4a03e49bf839b142d03e607a852507360d4c29f937f01f104b60ab841081f31dc458740f58a4a0e6c9bf80f9035214f407a40f981f21494096937f06a214fc0d9877114ad06ce29f85590f5e43fc1a886c308c21eb487d817906ce186c309855f04361d3c16e81f8825b03e49bf8525069e14fc2ac87af0e1e43fc36189490dc903e607c852526fe0e6c3664073a3ea30540398c9c81f3149464f84df26fe0e6c5eb40e381f21dda028c53f0ab21ebc0bc83530ee21e041e6402b825a0144015937f2a721be470f8085084a0f542a680e32b5104b602881a9025a4dfc2e9853f131d04b69bf812d0a7e14942ac87af21fe1eb487b90fb005606cc02885530dae0814230866d049a387c1ae816b1f010d7609c835d190e13f443b8329007e038ca0d424d813e34ac1da4205a67e2bfa0d9c12d0366149429f855926da1eb20d9c53f0a4a15643d790ff03664f1423081f98ce2292a0d9cb0525c22852096c051022b)) (q (ReplayFast.packedGroup 6 0xcc8d0853d005200f40d18a0710a628b42f28a49290a06cc00f8a3a806700a401e88530346013c291846f0a7a138c01981010aae007c3d790ff274228d2027ca01006711bc29184e3006500f6014803d06ae015401e804f05a6154c36983970b220c24521404f807a00a41ab804f00ab1464059818d0bfe2312027c11500aa04b4513804f274104b62c88055822a042402a8475025a14fc30082cc80ab045402a8108825b04540848029017627fc500822d003d0456014884f0079037e24580de816f136400f4055905a292201ec03d118e00a201ec03d00aa280c29f8a5d14aa32ac3d690f70229015601e802901aa28a452e80b714a900f6096803d00aa30945074055807a04b43dd82d3033229e201ec055025a0adc01481a3007a27f215bc0290682035415b412d858614fc09683a0859f20f400f412d858601561a385250a7e1044096875500a90b0e01480bb141e0d1c15bca070a7a575215ac50100fa0092159c451098d0936055820d049a387c012845100f654f487842b189aa1ec20f8c34b03e10aae181889485530cc416142858a56127a140c52b2681097e1b585c084ab15049d64035899e00d2126c0b104a9083e0848b36803f0a9c00f41db8156083a0a4c54d0cc9003e0b3800e81df068c01440bb81aa02ea076d47b01d903066768a3e808b164455c402b8a7a11ec2c5872280530114014802b15ee16445824029808a1484014853f09be0aa401593cf15e1013e89e858480530114014802b14fe0d3438140458056013c06080ef008a0524126861706b2545433981da849b14fc4268b90829300ac0608029101e2a92086c2891e090116060804500561f02080c53f114d03be0608045005200ac08080ef0a4a14fc0868525147a22d48aa862914e103be0158029008a0304080853f138e55948aa84530fea027c3c28559099e03ba080c99508ca2a94504948f278d03be3f590fb21ee0e72060c029005603bc30b8101029213ac060414986a21bfc0a4421b8a9a0a6a080c045013e14ec42140ef805200ac077885b09be232c55040ef8b46011426f8029005603bc08083490a7e0b3c3bd8480831f0f84266410186a21dec4df40ef93160d243bd898c81374ae49418174808b013c0158045099e026c080821b049a021c4aa808f031e23740ab80ee849b086c022802b015e138c2c88bb28203011426780290056086c080808712aa044c061809902ae19f40778a3d154a2dd429f836d0257467c3b44101843600ac0228029265202bc26c84e30ce62b2449c910b0fd643dc99f80ec8007000c0ba40ef837e376c78181e91e09026e022804f0056026c30b857911ba03bc26f8b9d2b8e04aa077c02b008a137c6868b9108ea0402057c4e31715026e0278045099e026c05780ef04360c4c1268d0d0ee9093629f824d178e52145b383772a050936043853f06920e2c1268b5b0d9e2eea126c5270c161c3463940ef815e026c02280290436138c56480870692133c07780e102de0bcc08f8ab3053a4d4c0df82b481df05040778ab28437137c02240af8136011426c84df1a1a303204dc045005200ac26f8a3d154a2e7429f838b1721011629280450a7e1b9c04d408f810e13ac4aa8113011e02bc228816f0b2a1f2c1ee83c70bd210c20abc0690bf1026e022853f0a4a00ac375835126ca4b8c5c84045809e011404d80290056052414093650c121fc43f987430e6e19cc1a48853037e49241429387151e0adc10582aa824728f435d92e2813700a404d81230a7e1e82091c029008a026c292802b06a2214c084837100a228f43bd8a34813700ac2db8149069e06fc92481f1101d0116027802b0aa6011436988dd29fe154c36985790056164c7c74045805601142a986d3024653bc29f8525094a0acc04d41238052149401585b702920d3c09181bf24921fac0f890f726a62aca05cc68903a209cc468409b8a7e149452188f501362e72022c0450a460bd40228523005214f405c855882932a944258a9c825719cc0df8fbc81f319c43a940678cea0b744648a26808b03ac014802b01f218bc0338281008a16445de40458a4a04ac02240f981f200ac2a9857902ae05245c98bff180e181c33b86170da643a20a4c02b0436011402785530da6125c0a4421b972e2e4424287eb0f2a12cc5b94157805200ac5518acf049a2b4207cc029005614940ab80f90216086c1588ad68437149429d830104362aca07cc02b0052055c29280f9141222d453840f9805600a40ab80f90b22293207cc02b00520ba40ab862f0a4a03ac07c812b890e14ec33a83752b2e1a1c3c687fd0ffe200c095878f22ba1e1424d93ad095e4da40a1856e81f314ec01480f882af14940ab834f04be0bb455288e906ea0f3212fcaa70a7e097a180c8a10ab10bb629d877082af055c4ff42e98056149401482ed060214fc17483198ab244e43d742e9805200ac17682e90627343453a42e9805200ac17682e906030c046868ada8603042c505821b14010bb629282ed0a7e0c041a785590f5e43fc971911d17390c062928157947a28fc1a8815685db2aac5538aa50c0619c429d839e80cf2dcc5518b9100ce2e4a159c6eb0909062e51e8a3f00ce28d2027c18b0056013c5798b0f00522a0c29f82a9869a1dc2027c2ed031600a429282a9099e54e437c804f0a7e16ec26f89df08ee) (q (ReplayFast.packedGroup 6 0x51d200ac12d0bfe0c3c04f835f004208341bb85150b6202b42288093025a008498b913706be0ddc10685ff061e027c0bd84e909d605a401c81910da60cf4282802b054a0054a1084d305b500ae2bd858301b50086096830f013e00ac27485470a6a00842b381530da21bc42f983e126025014900864700be0042015c007061e027c0c5818f0056185c5cd94050dc2498c090402b800e063c0c5812d0bfe0c3c04f835f279a501437083c7039a2e6c0cc808b297a0ca4195823b015a0414015408b83aa17fc1af838d032a06240aa8131029a49ec316808b047905561af84bb02aa08ea0eac5ff06be1dbc6a2871506561f420ccc007057506560ca807f187d063e003818b025a17fc187809f09d6185c5cd922b0dc2073493183a302d6078a07ecf751bde03f479c418b825a17fc187809f06be063c0c581310332055425d915b03da057499192868333063c18792ff013d063e0c7812d061e027c27585ff197a0d7c044819905e605a40c8818d0a3e476c6e88007139226eca7989d68333001c0c7812d0bfe0c3c04f84eb0112185c5cd819903aa0d7c6a28397065606cca15418f800e04b430b8b9b061e027c27581990bfe063a0dfc15302ce01940c88503164106ce3298240831f004c2a683e12812063c281851324be05a40b3839708c61944a154199800e0cec2f98f84832b0f7403f842e831721041af8191031a18540f6418986be140c24581950a2904860908f84825b0424095c535061e4c1c04f41219e4a07ac79c41158cf6183ca39410b800e1cca084c0070c2e2e6c36b8f96820b0f8403f88cc8203001ca8940ff85123ea207cc26315b503be2a181790a561e2a06ac0070efd031e1a68383187213d410e40c186d2223205dc34704c60c7417e8b74816f513436040af800e03fa055c00713e5029617c8226813b001c624408d8a820ac2039c52f11690156003805480cf001c8de4057890e135436f4055837e2c22028c007045100a624d84430d79001e00384410051013e8978000807b44b496287ea80674f2c2df8151020900b634392be805711449ce801c803f189c01180d923d5001e00388c3000e00b4015810906e200cc2938029107a007c0ed82b512aa003406180df182a1a245bb402b805200b405d800703b60ad400680df0056007c553402b805200ac003804f005a076c15a800d01be1a5429e8109017600cc29384d90e421a1c40187850aae00f430f84750e7a2ac201ecaab15720c24a018c44805b001c016853f0066149c1ba89550a02030c04c819f240a0622016c02d005200ac003853d03b61cec15a800d01be2a64a428ab4805b00cc02780eb09b201cc015802d06e60dbc39d8a8e805b00ac26c853b0066013c293932d0ffa200c3c787850672155c39d8adb08ea2b3a015c04f0066149c01e802b0212014400f88e5170e1d34306402b809e00f41ba802b0066042c5a68c5117c500ae019834b0a7e03ac42b830300561d6c3ae85b90e1e00b2028c37500a1013e00380870066149c027853f0226044404c80c300aa04241b8812a80ab088c0c440518f3200ca027c0070052021c019803d0226026405880ab009e02ec03382b5153a037c2ed8aa6809f149c125403d8066149c014804f01760e6c01e404f805200cc29382a703460e6c10f403d82122a7c1b982ce805714fc1b3803c800f001c2a9802b0da63cf42f98882808b190c7c4402b8056001c019852717721fa49e7402b805200ac0038553299a14f4014802b01aa001c019852709c6011423d85570f5e43fc02780510a4e0154014404589c614f401480d50066149c2ac87af21fe013c022805186ea0142022c39b158900ae02b80070066149c075855309c61cec039802b0da601141cb8309155501ce29e852706ea4ccc6a893cf0ab220f43d687af003e1c3c01681090c1a2dea02bc0070066149c01484e3016e02ec084805706e60142016d0f721f6149c0bb834b031250f40d8808d005e048401640578a7a15643dc87630f5a43dc02b94cb107e1bcc1024057958a1834548400790a6030400392f50a7a00cc293883d003e015c55088e716e20d4c3b8868900e5015e01992f50a4e20f402b859111fe03b202bc591155d001e39d80c101de00cc8ab8527107a007c02b800716fa04241a2841b09be02ba003c05722ae042c5e8800717d5015e8ab8527107a007c550810b1591001e0728527107a0d1429e81770606532c7e4889d0b72527c3ad809d014a048402b87c70362001a060c8530052068c060803309c6042429393cf06e620f400f80511539030601980b789c6149c29e8318805b031c016405587364df454f404fa25a00ce01488c7006500f6181949e806700cc0148087022602c405582b501be068c4aa80c3007a281c6768a6a807b148c0198029007a021c08980b101560ad406f885303462554061804f00aa042405b80c100ce062a060c52314b250a408087fd10061e3c07c8a56816f27fc5018067842a30ea02ac03d0066021c01481a310a6044c05880ab056a037c29e805500ce28c4a428a4c80cf0dd426c932d0ffe1d1c493830500ce292a02ac9fd290a2802027c055009e4c3405b80c0809f0d1c027405586d214f41a08303293e282c1588a08809f27f443f8a0a806700cc014803d10a6068c97a8a5f0a4620f400f8a390a7a28aca428a468067) (ReplayFast.packedGroup 6 0x7c41ab81bc83e306cc1958391037b00847a441af90a6089c30794910be20e8a00dc1db079e17cc04084510036059c9cd833b0c2e127c190832920e20e44010401b83b6020422883cf091656dc8b281db010211441e7848b2b6e05c428c85370be601ec24183a30036147425c845704da089c2f981af0746041c0ed83cf09160204228807b090614640de801b292e5244944929d046612ec9cd81670a6e56dc28e845704ae54cc28c82b1058a0b0c15d82b7027a0bdc0f842c5858a190431d83fd21350ac6125827f0561095e12b83cb05b512ee1948391004212d479541af83b60f3c245808108a201ec2418519021e06bc00d949109724e6c31694de8973122c25d41af83b60f3c245808108a201ec2418519047e12e49cd81af0977003c0b38537097e56da25cc321287d11860af8834876f55cca9b4007800e0d661a3933c844f01ec8bb421f88061d943ce8460827b089c5558359027a272c1db8a430972087c5c343b7876e085a09ecb9d09722e1c1138aab16f612ec521813d029e2e8225dc4b9170e089c55581830f7601ca25cc22715560d6465e95c9076e2e840a08a430f2e2e72003c007248912d600388bc8963001c2bf44af800e304a19dc0070675128e003950084cb001c132449f800e2e6a24ec0070d7d125e003929e8923001c5e44485800e243a240c007105d11f600389d688f7001c4dd4477800e2bb223ac007153511be003897088d7001c4fc4465800e2782230c00709c911560038c0a88a7001c5a2444f800e293a225c00716f111260038bbe8883001c5db443f800e2eb221ec00717e910be0038c008837001c56c4413800e2f12208c00716c90f860038bf887bb001c53b43cd800e2f921ddc00718210ed60038aca8767001c50643b1800e2b4a1d0c007156d0e7e0038aa8873b001c561439b800e2b821c5c007132d0e260038bda870f001c5ea4385800e2fa21b9c00715f50dc60038b9486db001c4e44365800e2e7a1aec00717090d660038ba2869f001c4d5434b800e2c221a0c00715150ce60038b1e8663001c589431b800e2caa18cc00716490c560038a208627001c52d4311800e2992182c00714810c060038a7285eb001c4c142ed800e2d7a174c00714650b760038b6885b7001c5b642cf800e2d42166c00718110b0e0038a7a8577001c60742b7800e2f32158c00717f90a960038bee8537001c4f4428d800e2e32125c00716b108a60038b18844f089c5d0822914864b1c5ce422dab8a05ca113c229044e290a114c229061e2e82114c00727622e8a113c0071746151c5ce92e10fd613a4112ccb30a064c1a10fc1a9167212d45cb41fb8dc24532014c029148a087c5268263149500a6003821f149e1b449d280070d2a29343438dc921a215040fd8791149e133c8f7851f1492292c0fc8487005225043f5421f800e293c2748007043e466c5274223853618948bf421f800e293c10f8a4509d24e9210fc007149e07e428f850306d250043f590f7043e291c45984e7282247ca10fc1f9149629242708223000e293c2a481fb0dda1df435b86af05e61a0c2748a49044a140c26191f30792291c1d6841300ea087a112c007260e293a111ca4b0ef21fac87b852b09c207e41b481fb0f220eb424d84f726b21a8ca8e421f800e07ec3c88a4f09d205d4524811f094507ee3f881fb043e29120fdc00703f628043f887ff149e088c16986d12716187452581f90a560c5435e42238fe2292c0fc852b0d7a180452441fb8446291439d81fb12f1088e3f8821f8ef2292a0fdc007149e33d40d480c3144e07ec1698311149107ee0038a4f0352289c39a889b149209bc50a408b8a8a1f12027c04f011507be0fd81ef1f4107867fc8fbb03c241c210ec6d525a21b4a10cc3690891085e29a9113025907562a3888901ae085c2b4418f8a9622bc44741238ee6195c32d86250be1040e03283e481eb51ec10740c788b212e205dc00700e6296c5f28007170a44b446087f0807b082c01e4073800e01cc05d80c7173e29dc181912d0fd61fdc3a287632356089456e8b690e3a2f2403387a8818f02ec06392c900e603d496481230606206c1a1810304ea08943ad80a5185e2f0a091d2c910362ddc59a82fd04ea14cc20a8c3881eb28fc52682ab1461031e03980bb01ea529418183690686282c2a2867302f229343ab80c704321cfa07aca3f193e2e4a05dc0bb00e6001c07a818f0a820ac453940f5800e0da4520858d265902ee09180730176063c96480f5011a28ba05dc12300e64b2405d826304ea2cca091c07318960d0c0ea834313fe1a1c091421588d620940004205810e17ca0f5ca1d029e28520cac081031501ce0398195147e2be40f581a3154d07ae0728b76832b1a1c0ca81eb13fe0d1c09141eb868a07561b4932d0ffa05dc3c088030e3e1c3c2a086870a66098c5528637182906560d1826315ed01ce0398369032a528c50f41958a820ac40c78a1c80e701cc0d194a5051901ce0d18369265a1ff487f85410562063c2ef807314d1063e1b4948c82072d8c0818b42831700940894189800e53e457d41558ce61b6a090d57d1e61041606d85c919e241c435290e481b719b43da8cf121b21aac839408b9efa022c7c24093800e2112045c6a1000100d633080350116132c200909081171034ac8402b800e185c46c4021800e))))) (q (q (q (ReplayFast.packedGroup 6 0x266206bc0d713ea14aca3c89d881af04f423580d72752261206bc9f506a64b8c3f590f7267e2762068d0412a1e40fa04bc0970e7618bc36a80d7031d025e04b81a90495025e220836b022a0c4405d83870506025c114820b0c060ab4068828c812f045404b8310822b1cec299844106d60e1c00795b1045103ce82186412195035e0ea856a803705dc300801a8117035c04589fb142a03cc0d58a11143614bc45d40f3943e035c04589fb062a285414e82a70a9603cca4e81412b92069c50b837b00e62bf4abb897481af035c08a8a17062a466c50a84cf05fa1a2450e80e78ce214acada40d781ae045450b8a13011627ec18a851f0ac606a450e8263029a287cabb81a512e9035e08a8a17011627ec18a80e712ea47bc06b888903d648cc2b584bd143d039e0758115011627ec50d80bd01ce14bc50e814d822a285c1b4867118720bf450a40e781ce55da08aca15062a022c4fd8115143e1a1c2a095c9028232443ff915d26be287208ac08b197a27ea079c2f91429022e50e8315022a285c29580f3142a1a24a1794790002287c50986e1282e13a40458309229a17d208ac0f3144615141ba811512ea0a6450a82fd0d12345a079c0f31439045650e8115144603ce0798a1710b2285208ac14d142e04542a2834d14264dfc5088c310ffa43fc50d86010a5e1f0c35e414d868e04560a68a190c5e287408a8a1f0ce219ba08aca19062a287427084e90229053650d8545010e4b649038a108293041c0014115944628642bc8a1b0c0211c485d408b86ea022a079ca1d062a1b446148a1909c203cc184914681e72874338852b062a284c30b88b521be13a450f4069823e0a02013c0010d0e027a004c33706ee0024135916d00d226a42e780e918c6305a004c0270012189c2f9833b19ad009e004832501e617cc01387e10391009e192800901e617cc363833706ee09ac633802700021a245dc402780120c9407985f302fe06040349165003a009c023851081e71b449694009864a0ddc1c880d9061205fc0c08425001200740348c23292a33fa004c0530bfa002462a802681c702ac295836d08fa02eca3c838a817732f405d40e1a5821af205dc73b10e100be0758870804300bc01082fd015e11f2017c021015e1192014c7fd1006305438790ff0e3e4b84071401b86a61d9c2ce85970fd600bc87d81b1033a16240cf400f8052003c46380bb022a0d6c070800f0052006c0ed81110226036406980b10266214416883c3280605240ff942b09e60fa43eb8e21080203ca0a4c3870496179c220411586b6068c014801b03b6255403e82b50a0203640998483053e0b5416892a107c608bcade40df8dba037a080c2ff087d03d68ff924124ed0386043807b03b600a428c800f017609141ad801b0102214416a92a109de54941f285f107a20f841c38441029e10f2007c0290036076c2a6810101c2045404083cf1c3e122c007857707be133493185d127ce03d208ac1db00360404014816d0222034c09981088203076c08040f58dba0084015402983b600a407a810182a611440a6819481eb00a41ab801b07220ca40ed80f527360f3c0b640f5918e076c014801b0a6e0d5c1c8832b072e1b4c197832d01ea044408980d301620094099848b02921b840d981cd23d903d600d802901c20d5c1c8854d065e0cb446381db00f60f3c25c8167048a501c1ef800e80530d5c00d839106520e5c46391c50e76076c36980670d2a500c0148475188a0e82014d40300520bfc622900d1fc20ba417682dd03d214c41a9947b1c4a0804107807b048a4c4a014c02909224b1c209401b8036068c4638101022a0c2434a940300ce03d41d0844b0922470445a40f5832e03d41ee947b06c9065e23a839f238222ea07ac54506ea05140cb80f505d1065e17981d1032e3b9c3a5815f0e3e06840884199aa4a1f3a091c2cf03a210fa08ac10100a2231c00d80bb2806068c1be86d700ce1a548018dcb209607a40ef8e5f1f8a021c15e8623046a048a080c85300a3006c0d181150202124c369805100e60e7418983cd18860d72080c199020105a616583cb0c76190c87041018dba12d4080411580360c2436e811502d2093c34b88cf01b212d4033904a82d3045418486dd03b6021c1e7815f0be60ceca9b83b9207e12340e281b509690456184801b03b6459408a83cf02be35b4a0c953701b217542364115822a173c6d68110822b1b74033869521ce397c101904a8037006c0a9815f029a062a06fc5f306763e2200dc1150a9a044c088801b016202cc06c80d30316120c70f848b01be05a49cd8617093e14dc19a85750292116c0ee81af0caa52540de41af846e30fa06fc1150222034c00d818b0916120c08980b302de56dc0f883df0911006e08a81db0226044405880b301b2034c00e84831c3e037c24581af0f5607c49cd862d037a0c84154824103ae127c00d833b1cb207a47fc41f1891605a429b8806837b122c9cd862d064208f20d7c1150222036408982370162076c069801d01be50242f98c56822b076c1e78165091615340b584c727360a8cadb83df0d25006e19d849f2079003e0ed83cf01021144245807b0036003c9cd862d06420ca41518391022a127c0de400f83b60f3c04084510a3214dc00d848b00f6120c00781672b6e06bc3d5851d08ae195c32a8945093e) (ReplayFast.packedGroup 6 0x43ec39b87f70ece2ee4368816d167a0ddc041912d26ca22145b88b010bfa08341c9416d82a22e944e7844104de2c0444d8d83155d05461b483072a3a2eca09cd3b101fd042e32190e281ff208c3438bb481db0a9c08480bb08ea1044a828452814b02940078028815b185c7c2401986ae526c93585a50031029e052800f015e0082052c00f0bfe0d5c00a830f02724e0c8898309013e02b42828e1f08a20074310816d037e017c32f82a1228209c2014c069004202bc01483b3089e0c1407f837511220a7417c8c9d182a0c4c3ff80c50e8e0ba41758377266e073c1a4941301150146344836f05f20a7487b8745014a1d3c36482eb08ea08249d14029804200a41d080af073e13fc20d40298052008424280af00a2112a014d447004203140579469225a083c072810b04c20682010c48105ea00841c5847d032a0a9c2998353095e00a499f4051988603b2010c2f500a211941a28021014d053e0a787fc80a351241b682f50a6645543f590f702a250a4028418d8da230a20bcc673027905de274816e829f43fc3bc80aa828b00cc04f405580aa112a07fc689089d03263448412816702cc13b834b05f20dca059c45305f2083a053c465095e030404ec54100a101a601980d480a300cc226403d807a035c13280a700a20c241c7813d0ce601a400a95150636128c30b80fe80d30adc0538051061204f414e82f305860ae415d4051813a00f615b80b3027a0a740a280a705b6014415b80b3027a01a4161835302ee00f2059c2bb056e029c184838506c601a4161853305e6053c62983bb016612d2034c0a705e601a409e830918e24e0c1c2831b0576127404c8779050e0c5a034c2bb014e0bcc03486770a560d3415b829d054e029c17984a3093a03220a2c0a705e60adc05983bb028a5272028c0510635051615b8141028a1c741cd40b3814e0adc0d5839b01660c241bb86d3027a45aca3d82c2816706ac1cd82b7070a216415d4069856e02cc1af818d00d20aea053c2b7014e0eec0bc80d7192220143b182f1056e0e1405784b7027905e60d882b7014e0eec4528056814f0adc05382db02f206ac1cd82f103460e9c09e946925f20aea0d1c38503560e6c15b80e5058505e606b80a705b60adc019839b015e04f404e83771a8a540c16140a78346029c06b80c5035d029e0d180c30366003c18d835104164f2c1cd8179056e015c24e93650fe61fac39b92c5045604f405383a7058506ce007831b04ea0e141288cbd07364e2c3fe90ff001e0c6c9b280568363003c18d41af80660e6a0d1c0330736511c15b409d813a035a0c1c20d03450066654801882a718ec31a8f70829b01ec23041438286054c0a681831c7103ce7c680f30c6a18cc81541a586ee0e5419181a386ee03641ed414989da14040438149022106861b9936506e101167bc80451e79067e0e3867d007e044a0cec373060a327c1b840a1814231620cdc56d23dd028e339828c81430284051808a82a306a423d40dd8dae066a019ccbd006613a408480dd006613a405740dd997a1eec01984cf09d2008423284af01ce02aa019c58701ba00cc9e587bb02a232f42a780ef2692088c3709169033a0c9c185822c833b4f2418f832902a232f40b788992a820b641854197892a087a0c9c197033a068c0c981a11e3a13840cf41a1834225ac0d74193834a06840c981af83a22d320d2ce851d120ff474341a397a2276c5a4872903a23a1424a8e88833b06744ed8b490e521a6a0cec19d0346067e0cf89de83471384767887b034307445a5419f97ae028452b419d9cce39ac1fe8e6883270eb40c94197974e2e945d48059148a2734050819389c23a6a06eccbd021203740a893cb064e05ba06ed3cb00ea387c3dd81ab01ba109465e8193054e008405784b108ca11ecaa385e50ebe1cbc10381d108f9065617a847d06da13fc0554193892e119413d847a80370d4c22285450035063e2f683d90be5060e0a983f31ca1054e0a1814d08120fc471d414d881a102c1eb414391b6552420783f9214104967ef81e503c10456065925481f301cc32e40ef83da4c1a02bc0f917820b34077813d275229bc02b8c0281f303e46038bdd059a03bc09e93a914de0d142a0868701820bf45e040f9859a03bc09e93a914de2f741a280f915aa06ac9e58bc116c2030c344819281f30b34077813d275229bc0728bc081df0a9c0778bdd01f232f456a8c030a5651e45e040f997ba2f0460380f901762b5207cc9270e961e6c2598c0281df04f416680f901de29bc29a802b260e301a07cc2cd06fe085c53794cb0eba1c3ca438c0281df04f40c1807329460d841b393c915a9015e299835325c219c43f580b721ee301c99f8cbd15a900ae02b802b00ae150c1a28687060e030202bc11501f203bc02b8a75068a4b2443f8b6681df03e41b4932d0ffe4574414825480af045402b818326564ea409e80ef15b62c9c96482d305562d9a077d3a9011a04f202bc183005700ac1318a74805700ac9d4932b027a098c6018b270dd20b4a015c367058600ac63882cd10120c6a015c34706fe1b74237813d060619cc15d802b0c2e121c26a8057186e14ac3bc812501de437c342868b0fe2058c3c882cd1e02126c21b843502860eba08ac2630575035e08a80d713c611ac4fa89d9029e1134274856a822b1b5406bc0d70176)) (q (ReplayFast.packedGroup 6 0x1560b580550036021c03a80a506124a0c06f8617093e065409190d725220622091c1e903aa115206fc0550036037c1e7812323f907de430864c81bb03747d981f7203106267db8ff503be40d2091c0550036037c1e7816b00f6057c23c8075061202949418087020e024495481890be6080404b84c902461734285936124ee1f3c24f83e7219e05ec7be420182d6015400d808700ea0294184928300f6057c23c92a90312025c0b580550036021c03a80a506124a0c03d815f08f24aa40c484c90b9a1f3c24f8fb32032077c7f4418984ba19a40d1817b01b9037e02a801b010e122c06f80970247153444b40df80aa006c0af816b00f611e403a8309014a4a0c8d140dd9fce405c0ef8fb080eb015400d800f00aa006c03a808710a6037a03ac0550036021c17980751ada062421f8331059e048c1398195040e1cb439c825f04b6030c30e80dc8313015400d808705e601d41b4816d040608040c44203a69e1042100c16d03a20da41a383830ebe1cbc0ca820683134d3c2094055840203ac02a82f3014a0c24101828906e60d3433981890fe21d0c37694d903ee1a243584189814a0622101c30901250436075802880ab080c00d843f014a0c241a5805525060432101c37f00360806057830a802b101400a41ff880e00520f8c403002901de03b801483d711cc00a41e989c200520f2c47f00290776200801483b30ffc00a41d7881600520eac4db0029074e1fd8014839f0fe400a41c987ee00520e3c3f5002907161f98014837f0fc400a41bd87de00520dcc3ed002906ce1f5801483630fa400a41ab881a00520d1c409002906562f28014831f178400a414f89aa053a077c4e901dd01762e3805c830f10848c3417d81d6085a02ec05d07a6074a0bdc3fd002905b6143827b08ed01461cf83a10dae02941a0834900a21fac971841a80a30dbc34490f727fe01420b4c2150f79054e85a90ad1df613240ec4151841a0d5c1bb833c829f1e2414286710a560c343c8931e8297027422f8658828f1734063c0c707c905164438f2c8287063c01a4139989e0052001c003022500d601a8433002904b6063848e81ff11c400a402b844200ac1cc40e390ee20ca05bc41d00ae02dc79a8f710c863e0a05bc0e3016d005e0b483cb002e3cd207ac0f50239038e31e863f1e5d02de7aa8f331ede19042218056815701ec8e140a7993e2a22051c68708990286218814300290276216886f0029020e057801a80430eb400a401b810602ac00d847d259a1ff487f802114da029c1a74083803611f4232814f2599006e2a2801a8043038c0968020803702741c540158146028400d801506a603fc5e98bd10a5a02dc04140ff8036005407f8033157502de33880b681ff006c00a8bd10106028c050868901b732749d587fc812f1b84931401b803630ec00d861725fa3e5a00dc0a30142006c36880ff193e0a9200dc01b197a025c04180a301420d4c29981392b9205041b780b70f2e051458b92fd06120d5433695c902960de4a6b8cf50a9632f40be803925e217cc0dc814701b6025419e8563055d025e04f809717f5051605180a1265a1e5c3fe90ff223a2fda09cc0a3014232f4041803d01fe0f84a26911c8037006c04180a301422b1c99f87fd27562faa07fc0a50451006e05180a1193e0d4c041801b150a2b34a3f8d2713221fac0c190f71525006e05180a1267e4c2c1ba947f0035028e09c8015070e0a9405d83b5028a092c1bb80a304d208a404183510fc9028e00a8387028a092c1bb80bb076a0a94258852f014616cc11440a3853602bc05180ff1a01051600a8387054a0294114820b04520d44304852f002a0e1c05d83b50106061c9b286bd0ce22c5a07fc7eb21ee065200ac01502a2028200ac145002a03fc4d1816d1322054c4f2416d81fe00544d181a9136a1b644f24151835603fc1bf8216802b06ac1bf801502a2028200ac015028b020c409875d0e1e05ea00ac145054e03fc1b48015294602820a2c08305fa03fc0b68991010606ac4e193a9014214e43ad90f7192205120b6c083035603fc4e193a901ca028207fc0ff02da06ac9d881a3014103fe1b480ff0f762b24a8e82fd010506be3f592e08357020c17e83632a3a10f20d1c0e50105065699f808282f74fcc0bd875d21fe1de45f5417b85264f6a0b6c30706d205b4a8e8bf282db1a1c2a0830701830d1c06041539126020a050c16d140a054c52983112b9205040508a6301061a1c64885410ffe45749af8a6082db0284531942f0105028618884e902da05ec0ca897d140a299c0a98a53282a28ac1bb8a5f0a5e1804050820d0a1a4dfc51c40a1817a15e40508e76832b054c52993a5062105ee0a98a53062205ec52f816d140a06543f593651432054c5298183145620b404141958622151c112417ba74a299a0b6c153197a294a0a9c3690106202c5304151a656085a041c08302a22e92041c44101061b442b584e901fd020e5d88083088203ac5dc8097155e1f5429786010036291c9958b010af20d4448681531e69020e0a88ba50882020c523816d25ee2ee20b6c16d02a22e942208083148e02ec55792d102f6273ca0a8b3d00720ddc89b820d057e00520b6c083148e273c580816d1772180c14885791e6905b60a88ba525ee1102041c35302a22e944e7844117621bec38687130e2e) (ReplayFast.packedGroup 6 0x1294017411f852e09f41448aee81db03b4107411b8236075c00a9012823738440bd8e1482033d540a68f7a81cf05ac0b083b681c3112417e83632a3a10ba046cb1b1f7202344d2837f067205f40939481160502360708af50606023419c40e196060ce49d4808b05fa03943448a871636098c07388ef1639023607093b10119038657a808b074a2c6a046cb1d011a2c6a06fd32d029e1ff408f90ff25a2030497140dda46e47ba065c1412b9102e630b8dee814f0f54451407d814e2b6c03e8aa501723434544407d80fa282406e8abf01722a240538adb04f24dfc54b407d8836029c56d80b915120a2c29a8135159e18149b287f30dde01f406540dd814e037a05cc0a701722a5c0c180df157d02e60538adb105a2aca053c41b01722a249958a09014e2afc0c186d1152e2acc0e886892806400c34a86e1183a498c0ca8ffa8173038406e8abf034a2a5c05c8ab281c3106c3688abf01bb2b3c9b287f70ec60da467140a786d2029ca518aa4814f029c55980dd0fee1c1c2fe82fb0432026494c827b152d03763b18812814f0da405380dd1329029e07080a7159d03860708a9708360d1c43f830715ae1fb4274875b280a2acca228689004624dc12c40e18a660d1c1b4841b02360c1c5528359063a0d6c2fe8ad7226613a412640df95b60a541b486f7159d03769308ace819703fc0c7864a81830d4c1a8808a816b0c1c08040ad89d201ca011c055004600b40c6807f010a0c240b2815f02d602b405a84a5040e11e40bc861701de1b840e081cd03ee062464480dd032e40f205ac055004600b40568695010e0634184815f02d6027c0bc8617016a054c20f804e816b048c61590dc815b008c01680ad010e0214184815f02d602d434a85e3013e185c33980c10146439477f90dd250212a40a940c1852e3df477684ab208d02d602a8023005a01fc042830902be05ac23c930901de1cac370841f039a468a056c055004600b40c68309027a178c0118055061200b40c6813d02ca4b440af95c905e602b451e89ff0eb228d2056c02d00fe021c04280230612057c02a816b02ca02b429680b50182082434a40c1805a021c011830902be01540b580ef013e185c26a867121ad02d631782f3250249fc984872b013e185c34b84d5084e19c40708641217902b64e3947f172100b6011830902ca0154968815f2b9205ac179802d0be602d40c780ad01823dec0f48aa516ea4cfc1a987fd21fe349c5c840c1947a27fc51a81e90ce215c2056c673004600b42f980b5031e0c2405640b580aa008c184802d016a151c2f981950182225c370869902f23e12060c16b2612015205ac695032a008c060802d0be605ac05a80010be60e64799827f05161e940c18848816b075405a40c1805a17cc0b5809f0d2a07540ca80b58d0e4362016c02300aa05ac9d24023805a493c01680cb042e030406f805502be05ac0b280b500f615ac98481ad03260f3c0a2930703da48c401180cf03b61fbc99a86511e65051617981b7018a06640c08a09157e1a4456b40b582ca05ac06f80c1019600b402a815f05e602d40c08199282e549406280ef020500b606580c101be01540af816b02ca0bcc043817f2612064c2128169028a084c0d381af0a0e02d40c0866d282e0b04164800101de0cf4110802d06c21ae20d7c26700a9069e30b818114122afc4ca8aa5052651520b4c16b00aa021c0af8419040e05a20a2c0870182032c0b2816b01be507c1798145016b282455f80b51565060621c8498816b0d8c1a288130eba43fc05a88b70e1105fe0c0817f084903160e48f631ef606cc7aa40c1818208542f9816b249e069c06241ad835a07640f88f6c835b3d4c0d18f50834f030436a414d82f63dba062cf811eba07c47c440c18182085406f805502be05ac8cd85030a0a064c0a680c500f60f3c0db81ba829b01540b5815f2336140c0c985490182085406f82f303da06b43419231029a022401d821f035e25ea0a6c56b0a92466c28183cf019e1fbc328810f0c9202640a6876919661c32060c05502be05ac179919b034e07b434185450181069e0b58215034e01943eb83e523f2549402741a780aa05ac2b58215249e037c0af91d50392088c32881a70401072611281c903e23d3a112cf6103723d4a111c16b02be05a604f869502d1087ea588d8a842b037c02a816b05e6021c10a809f0a86085c06283472abe518c3ad861d21f64e9c69740c5813e087c06292c713bd03162ed8ced018603143f786271675087e4bd8687182a030c0628a290c4e1fba10bc16b2692015210ac05502be05ac10441af84a6277c65981ae841313ec8cd42078a8e106498484c48407080c103908d036642f2103c1bf0362424a101d0ad20fe05ec85341bb8a9206ea0dbd241036d080607c8617212e435c0d990b0836f033c3f741a780f6021c8cd93092a6e0f3c06788ac832754dc185414d83d2295a091c4a9094e3bfa06fc055042e059429a8191064241ac0b580a926120532065c05502be05ac0b280cb042e05940b5815f00aa037c0b2816b02be0154065854b034e0dec6b68041010a00ec0c9816502d6057c02a80cb0a96069c1bd803b007e0d84195831f065208ec4cd830b05b219b4179919b0a3e30e2065c54b034e0ca492a808101964c2408e40df8a96069c194919b26f206da03ac3810001))) (q (q (ReplayFast.packedGroup 6 0x152400340a589da001a04dc6d1000d023e2b58006810f158c00340838a6a001a036c17b2099019e033808700da3d847b680f703623d4a036c067010e03dc034c0691ebe06cc7a84069837e05ec7a74067800e021c0408067249a17342b5930900d219442f887ef0dc2033c1594069840a019e04380f701c1015606880b304924312028c1d721a5011602280511c9e076472d405183fe07748614045a13238cc0d5908e807b028c0af4033a336001a00dc14701ae00ca003c007003600f43698044800f001c052805100aa006c3694055803600f479e8f8f0c823de200ac0151bd23d840de8f5280a3006c2c040298b3e499200dc0070106006c05280d50a9a014402a835521e60c2419483a7005232543fe871b00d90156028800700aa019c0148007014a0674a6280c880cf020c00d80d5011e03dc064849f0c2e3d64010868908910156041801b014a32743fe90ff033e214c02a80ec80a3001c06a806907421a2400086e100ce0e7c028869929d1019e05280690682020c00d8309074e00a464f83b080ab068493688310671003e32d8111025e044a003c0830036003c36b8007007a15e424e816d20820a3c0be400780ce020c36b801b001e214c05a9409018240b48078055016a1b5c034816d01360ea4127852f20da001c2238e9482fb01a41a0834b10b20c620b6c069087e0e741c487490661019e04186d70036003c0338695209605b4060c0830036214c060416d80ce020c00d8695001e15e424e8f8c82d3010492140cba426058444440418082032a057c1b11bad020e0578082826716bc8df40ffa54e08fc2d787e681af03fc0a380d6824b04940f781e081bf075c0bd8df703be380205dc0bb0281023647b808c8177075c0bd8e30806700cc4c9854501762714099897f13a24b343fe90ff25c227b205dc9ed13a200cca828992806700cc05d89dc806700cc04f826313d9032e02381128117269c04589a106d2202c4cf408b819611344d38cbd130e267c99f913d00364be4970899d2752022a065c1691342269c00d80df061a0dd445c80cb130d05a613189a681271a5405180008107020c049412f825e052a092c1251f59057e4d685791f1904ce9d4801a815302a40994151820e117c32a80b6829b05340a890af036242fa0a8c1d90372428a0a6d09520fa0714844414783ca07ac02b41458d563d9a046c41d011905060a0908c825304a47254137828a3812017c137202500560178015039e3d3a099c133211105167f281bd1fd504a6094908a8283393400a90bc826f38540de901c8267428c0de8e488257378c0e38f4e81eb07746f6408d811a2c32054c0a90362071c71740a9a0fa077471e405f80be14d49b880ab0daa08742ca915a80bf4ea429a8cfb01ea04c409b84150c2e017c0548595079e0444095806b09da217a07ac53503220c8483580a92752105430b8133020e0f3c043807b23a6058407a413d86460c7ca0d41338a6a33ec133812b822203dc084806b08be4b9202fc13102261404087805f079e059c0db80f70405048e07e81231bc607646f541238356048a094c1bd03ba4292091cf5503ba053208fc1bd1df1046e08d81b1038e38d208dce4303ba420a084c109214e39340de908c80c7151c8b280630e5504666f98f5d037a3daa086c1750dc600d2085c06b019e1164099801d026204a2084c10920fe071c718410983ba0512080c1d31bcd03f60a68de681ef4aa4927811281d7046c80a902303ba385a070c1ad0201030e07080c31eaa06c47b140c383b207147a740c182da0b3c139833080db06149c580c30c3a10ea014c02900da003c045406d889e01b418980c10766216418040c180da0c4c17d806d062606a4174827506c60d0c1c1875d21fe03aa036c06d05d203049bf83048183113c03682e903520ecc1bb80a501824cda036c06d07660294045820b0182113c17287eb01d501b612380a50116113c036882a81e3417c82781b920a903ae536830081c33d7c7a881b91edd02e6035814681671904085409b81c20e22017cde50366378a00cc0432391002600480b9005e000404d80fd01660044a078018816702e409180eb0612008c30b80b31bde03c407b81c31cf103f601782c702bd026e04180b9274900be04180b9274a002405c86e105c645a401785f506120e340598f96805f047c1ab90f3072202cc01180fc803344c47a486a51ef90046000862b0d4a1a8c7bd400981060ddc8798617001244dc8a380b9013602cc7a481f31e210026084808306ee43cc05c8023021a0d5c1068811003200bc2a38515001205bc031801080130d5c10683770a2a057433f84c728420464287800902a10436011810906ee43cc30b810d01d637bc07b80bd1cf10436011808321e60a5c0bc86d1031a01dc6f94109810603ac09540b3852e05e2041c0eb0212020c0598377021a351424f861700aa03f2059c109027a02ca05cc0eb017213ac438413d861209f407640b9827a050405c80b381d6020c30b849f014a048c1cb8f4900a202cc1bb91c51a8a0cfc19191c129d61b0205cc13d01d6020c0b580770171057e075809e82a738cc0d88e40829f423c85481bd1c9d05367b781ff1ea1051671f81b11c990506084813d89d200ba05cc49f017104260758083021104d6149865c824f3d647b381b91f09048e0758033013e) (ReplayFast.packedGroup 6 0x7403c81611dba05ac0b380490b4e3b147b380371e810126052816b01ae02d42f892630b9e012402c82e105be3fb202ccc6f1fb1012602c8bbb04c62ef2010c0a5016a021c00e81b108863d9200ec1d900fe01c4055924107ca195400b85830aee015c0da801d088600847fb804921c1024692692410cb1021e052801f03b207741d580b5010e3974044c07f0235021e052801f016a021c044810310ce167a044c1d9036242ca043c0a5003e02d403f8c2702fd01e60ee8de480db01b40d881dd1c2501b670881c720210156028863d0c82005c70c81c70ff24082018c03100da005c088845f013a00e605280f68063010c0188cdb014a01b40a6801700ca490402a8087007221d2036c62f014a17ca018c043014a01b400b80310c8218f46a7901700aa35340d8808700f24082018c0a500da00e4018863f1edd01e60328875248100c600b80311a8e01949208055010e21d2036c62f0be501460368051230e02a2036c05100da38f472481c51cad01b603681ab038e42ba036d0bf03a6428a028c05100da03d4724406d80a207747b840519eae01e40368053230e014485f407980da38bc8c38e5680db01b471780531ca6068c724406d83563dc2029c0b51041010e211924e8077053c0a981dd038e4202018c0c72049000e07b80e10be603840478651013601a41e4807f006600c428f808310fa48dc06c80050116000c031811300da2054179815501323f2433981f910b228f2018c08b0c2d007622181d9207100360068467022201940608469021e024401d801d24ee007c01880bf016a059c0b083e5023a54dc31685770642256a018c00d0222059c10e400d8086033c06c8031001a0304231851300a60f3c0b581610be654dca8386ca80a703dc029400d81a60304043803908b2003422e80e9016a01c444f91a2801b010c01880cf010e007c01c85170172029c2bb8079001a0f1410e80bf02a2044a03cc0870072145c069812c808700c40b380cf01a6044c021801d026202fa029c5f3013900c6069801f00a600c42418087007202d41e085f3002e027422e8c8300e723c40224053820e08fc95385f3016d00c600688a8803f025c008c653003e0224008816102c6324c04e80712855007e00888710112025c00885fd00a6194c04d80c1010e00e401880710196007c05583e50e4a549446381db00e6044c088818b016208e411b810b2a8603e40f14073918e05ac0b3808106fa01cca4880f9024901ce1ad80e28063022404b80111926193c329809b013a05ac0b3808101ce049c039865d05ae16f416a8695054200c2039c0110d2a059c0b5864f0ca603040438073006202b4a4888c701a206441d18725020e04f41134031810201ec16b95570b7a01e489385dd065200c4066950680e701ec0088c770cd6231c1e780fb00e60254157954e81cf02040b3816b0bfa014c04d85ad0cc6185c8d7867904620d6c6c380e710a604541be40dfa026405c0e29010812f324c04b40c7a03a06e48094097812e17cc06140bba152430c0dc908e812f167c04b40a780d6031a04bc3c90112021c2fe8039014e014c05d8097022102ee06980c6814f0f2404b801b0be6324c07e4097800a040a044cc9301120382046c211071e0d6c18540898ca617ca03fd24d0b320442034c0690319019e0c2803f010a00141e480b500c303240be8429078e1b84261403f800a0f2405a80c902fa1c2a005c0b50189001605a80c9000a05f4011800b014e107c26189451ec205147a040138ca205b2005c0b5002600140648067011200fc03080e1030202d400880c900ce002ca6180230b9a17cc2f880ed0d4e0232030c17d0192130c04b80c48027001405a806100ca01fc00980c4800b02ec06480b500ce00140118f4081771f6406480b500ce00147b186ad019202d403380050fb242ac2f786a92159004e26485cb0435002e00580130111005604583d50029022e00a85cd0be2005405a80c90116008c032946700ce4e62045c015016a16a48b285ab01d6205c06f8df8802b004405a80c902fa130c4a280150fb24a9c42e8041008e090c8c188f70115005606480b502fa130c37080c9016a05f426189450b96005434986670be210ac01182d705aa0d6c9584015816a032409d817d098a056c42e842b002901b630b865d00c7050405d8e5503ba424a008c0b5011e065c0088193016a00d40b2815b01de489c05a85f4802302d4047819700c602d40ca8023244e0042031c195004602d40b88133011e065c0828429040601b43558062832f194c0144105898204120cac0b5032a324ca6481950b5e324c05a808f02fa032420b8653242e130a0cac0b5011e00d432985a50b3e4fd42f54193809645f20c4c1fd078102ce059806680db06240c981bf00d9064e82781b320a906367a98f6103623db20c4d05720ba06c4828406380c6421483d81c52121018e031909f037242e2031c1b103b242aa003c063000d017e02f8006814f029c003417782ee001a056c0ad000d06160c6800681bb037400341839852001a0c0d3b1000d05260a4800682ff066c00340ef81de001a08ac115000d05f6984800682f74d24003416d9166001a0afc88b000d051e9688006825f4c1c00340eda28e001a06bd199000d03563f7800681a341ac00340c98a8e001a060c561000d02d627480068167)) (q (ReplayFast.packedGroup 5 0x293442c8a58804b14b437a822101b5008e02c8bdf178603945384019813e052434a82f3014a02cc02c87a314162b04299836900fa1de43388c530fe2382c9ca4015814a02cc909400f801e004c00188708027005400982ef230e02d41df86e1009d005600980b5002a00d401180c4802b02d409781810026000c0458617002a023c03487fb0792130491b800502ee018c07580191b9a46e200ac0b5011e02d40098003025e140c06484c30792001430b80632372026c09a80ea8027029400a801302ea0f54050842b00962172009c0a5011e021400283c900260182011c3c90009005601180a52992061400a830a8023011402f400f801e02d434a400f801e02d4013400f814a02d40078011007203dc0b5801d005e00941c0906910da0172012c037024e1aa48624011814a03dc007816b00f6058400e80b50022185c015807f070201d42be90651de60ccc20a4011801e004405280f702d601ec0b380b5005e0094015c0490185009616b802b25660a7c012402f814a02d40284011814a004407b800f02d603b4040807b02ce007405a802f00760146a92819900a900ee16b88772222072c9478d7b009200dc05d869f024d00be068801d016a185c07c8f74801f029405a80f7001e01fc0178199021100be05a80a501ee003c03f8119016a029407b800f00fe007404d87fb0ca604a402885f70b36029405a807f005e044400e838100761a7c09c816300ae0884a44827b00b604da022c045038e06ac7b1405f9ebe04047b7405da13a42dc0d890ce80b3017c04f405780ae3bdc08f8dd880af015c0e381dd1de9015e0578dd4808b37ac0e28de4806f00dc078402f80da00ba01cc065012100de02281b103b24162015c2d505ae0d6c959401d814a02d400e802b007205a403f805701da00dc0b09291070200041108307200a3bc48268fd704f60b9c256805c806f029405a80370071015e05285f30073029407b803900f602d4052805700b2012692080490121016605280c280af00e400e80b5014a0164035810700e2037c0a6864100ae111c74e81c51d3101c605280b5007201640a8806b814a02d401c807b0186490400680dc80b3167c02ac103018500e6015801d014a02d401c809d00e213ca022d053038a413201bc07f02d20162015c073006e029407b816b022202d42f9809d00d60f942cf85d700aa00ac0224073814a05ac07b80b5001e01fc02cc01d0255003e088809d001e117c024c01f0ca900de05280f702d6044405a8021013602240a54021814a03dc08880b50be6027403583e50b3e175c0188072803b029405a8087003a07640d88f63004202940d88087016a) (q (ReplayFast.packedGroup 4 0x32004c007014a000c0078009003a06949bf801f0c2e1a5401888f102f24332004c007014a000c007801b012600247974007800e000c0598870800f004c00a800722ca0282003c01301420064003816f0ae621ac009802306124a24001800f006620840418193001604fa003c01900460c249448003001e05740a380170e761284023808f1042001c1de808c802f008c0ae814700de006400983092512000c007815903fa06248be86170017009422f801711e2002a012c1830032000c007895501aa533c07f800680470064001817502e6012c08b806f0942056200cc0350027006400785f3002600540478003005200cc041885f02860104023804d047e001a00cc00f002617cc2d4842a802b000c34a401380061a540028417001e503c0a191650b56000461f869d1bf1002e0798179187d001e00a80bd2305001600785f28007000c00785f3001e000c01f801302d9000e00c8003000e00141e4800a800f019c9274003804e008c1848025251202d40be8617000e000c8dc81e2800702d400c8002804f008c184800929c6002405a8120804b02d401a4023816a043400cc0b500ce532200ac09b0079004e2f991ad0b52057a007c01310ca003c009809f002a003c0098185013e140404c814905e602944aa80b300b2055c00c8023004a) (ReplayFast.packedGroup 3 0x2029400280a5000602d4008882102450006007800102f5000e000800f0daa000c059801d1ef1000e007808f014a006c7bc40018006002c04f800700020294007801b001200340b080130b4207ec06140139e8649348fc86c51edd00362f981228013061c02180530021000600480152806001c00780a50be600b400580030002028c478807703ca07d2005c007014a003c005802d0041002e0058007003a0294001800f0be6003434a801311e2063c38c4013a0ce3fc40f3902a801b0024a83400b872e001c052800f02ce04442f9942b0fc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30507 : (runProg 6 (evenMask 217) (s30507,get4 s30507 0) p30507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h60 h62 h63 h64 h76 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s30507 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R Z7631 u64 64),(R u1 Z3 1)⟩,⟨(R u20 Z1007 20),(R Z5061 u91 91),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1831,(R (R Z5797 u102 102) u106 106),Z1831,Z1831⟩,⟨(R u62 Z2748 62),Z6808,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u76 Z178 76),Z4203,Z7739,(R u76 Z178 76)⟩,⟨Z1209,(R Z5210 u91 91),Z1209,Z1209⟩,⟨Z2050,(R Z6124 u88 88),Z2050,Z2050⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6956,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4475 u91 91),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u20 Z1424 20),(R Z5444 u91 91),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2313 109),Z6368,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3385,(R Z7396 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4761 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1627 u16 16),(R Z5601 u106 106),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2511 113),Z6552,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3672,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4012,(R Z7654 u88 88),(R u65 Z31 65)⟩,⟨Z1108,Z5097,Z1108,Z1108⟩,⟨Z1858,Z5980,Z1858,Z1858⟩,⟨(R Z2810 u39 39),Z6830,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z262,Z4232,(R Z7770 u104 104),Z262⟩,⟨(R u93 Z1287 93),Z5237,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2161,Z6212,Z2161,Z2161⟩,⟨(R u60 Z3060 60),(R (R Z7015 u64 64) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z465,(R Z4527 u106 106),Z465,Z465⟩,⟨(R u93 Z1485 93),(R Z5477 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z6412,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3467,(R (R Z7418 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z750,Z4802,Z750,Z750⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5639,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6612 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3735,Z7498,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4130,(R (R Z7681 u64 64) u88 88),(R u65 Z65 65)⟩,⟨(R Z1145 u88 88),Z5122,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1934,Z6016,Z1934,Z1934⟩,⟨Z2856,Z6854,Z2856,Z2856⟩⟩,⟨⟨(R Z299 u102 102),Z4350,(R Z7804 u104 104),(R Z299 u102 102)⟩,⟨Z1337,Z5262,Z1337,Z1337⟩,⟨Z2235,(R (R Z6309 u16 16) u80 80),Z2235,Z2235⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z512,Z4568,Z512,Z512⟩,⟨(R u29 Z1501 29),(R (R Z5525 u91 91) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6456 u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3564,(R (R Z7435 u16 16) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z908,Z4827,Z908,Z908⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5676 u91 91) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2587 49),(R Z6672 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3773,Z7564,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4162 u106 106),(R Z7707 u104 104),(R u65 Z116 65)⟩,⟨Z1173,(R Z5150 u106 106),Z1173,Z1173⟩,⟨(R u103 Z2023 103),Z6058,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2927 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z343,Z4406,Z7833,Z343⟩,⟨Z1370,Z5303,Z1370,Z1370⟩,⟨(R u60 Z2256 60),(R (R Z6336 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3319,(R (R Z7300 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z600 76),(R Z4654 u106 106),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1553,(R Z5555 u102 102),Z1553,Z1553⟩,⟨Z2467,Z6494,Z2467,Z2467⟩,⟨Z3618,(R (R Z7454 u16 16) u80 80),Z3618,Z3618⟩⟩,⟨⟨(R u20 Z991 20),Z4854,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u103 Z1809 103),(R Z5733 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2645 60),(R (R Z6782 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3861,Z7586,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3980,(R Z7637 u88 88),(R u65 Z19 65)⟩,⟨Z1042,(R Z5066 u106 106),Z1042,Z1042⟩,⟨Z1835,(R Z5807 u102 102),Z1835,Z1835⟩,⟨(R u62 Z2754 62),Z6815,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4208 u91 91),(R Z7743 u104 104),(R Z190 u84 84)⟩,⟨(R u20 Z1213 20),(R Z5215 u106 106),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 Z2121 109),Z6148,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6964,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4490 u91 91),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u76 Z1451 76),(R Z5449 u91 91),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2317 109),Z6382,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3424,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R Z695 u16 16),Z4770,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5608 u102 102),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z6564,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3690,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4024 u106 106),(R (R Z7663 u88 88) u104 104),(R u1 Z36 1)⟩,⟨Z1117,Z5104,Z1117,Z1117⟩,⟨(R Z1865 u104 104),Z5988,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u103 Z2829 103),(R Z6840 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z275,Z4314,(R Z7774 u104 104),Z275⟩,⟨Z1310,Z5242,Z1310,Z1310⟩,⟨Z2198,Z6254,Z2198,Z2198⟩,⟨(R u60 Z3067 60),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z478,Z4534,Z478,Z478⟩,⟨(R u93 Z1489 93),Z5494,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z6424,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3505,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z774 u80 80),Z4807,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5656 u91 91) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6622 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3741,(R Z7509 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4138,(R (R Z7686 u64 64) u88 88),(R u65 Z69 65)⟩,⟨Z1149,(R (R Z5129 u91 91) u102 102),Z1149,Z1149⟩,⟨Z1943,(R Z6028 u64 64),Z1943,Z1943⟩,⟨(R Z2865 u64 64),(R Z6858 u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4374 u91 91),(R (R Z7811 u64 64) u104 104),(R Z323 u39 39)⟩,⟨Z1346,(R Z5270 u106 106),Z1346,Z1346⟩,⟨Z2239,(R (R Z6314 u16 16) u80 80),Z2239,Z2239⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7199 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4576,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1505 29),Z5532,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6464 u88 88) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3577,(R (R Z7441 u16 16) u80 80),Z3577,Z3577⟩⟩,⟨⟨(R Z931 u84 84),Z4833,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1765,(R Z5693 u91 91),Z1765,Z1765⟩,⟨(R u113 Z2602 113),(R Z6709 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3816,(R Z7568 u88 88),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4167,(R (R Z7711 u64 64) u104 104),(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),(R (R Z5158 u102 102) u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6070 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u113 Z2939 113),(R Z6909 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z347,(R Z4441 u106 106),(R Z7847 u64 64),Z347⟩,⟨Z1381,(R Z5422 u102 102),Z1381,Z1381⟩,⟨(R u76 Z2275 76),(R (R Z6344 u16 16) u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3325,(R Z7333 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z607 76),Z4675,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5572,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6510,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3633,(R (R Z7459 u16 16) u80 80),Z3633,Z3633⟩⟩,⟨⟨(R u20 Z995 20),Z4863,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1819,Z5743,Z1819,Z1819⟩,⟨Z2666,(R (R Z6786 u16 16) u80 80),Z2666,Z2666⟩,⟨Z3868,Z7594,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R Z7643 u88 88),(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),Z5088,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1840,Z5853,Z1840,Z1840⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z6819 u88 88),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z4215,Z7748,(R u65 Z227 65)⟩,⟨Z1217,Z5224,Z1217,Z1217⟩,⟨Z2146,(R (R Z6174 u16 16) u80 80),Z2146,Z2146⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6977 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4495 u91 91),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1470 29),Z5458,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),Z6392,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3454,(R (R Z7408 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R Z720 u80 80),Z4774,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5618 u102 102) u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z6578,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3710,(R (R Z7484 u16 16) u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4031,(R Z7668 u88 88),(R u1 Z41 1)⟩,⟨Z1128,Z5109,Z1128,Z1128⟩,⟨(R Z1869 u104 104),(R Z5998 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2841,Z6845,Z2841,Z2841⟩⟩,⟨⟨Z285,(R Z4324 u91 91),Z7784,Z285⟩,⟨Z1323,(R (R Z5249 u91 91) u102 102),Z1323,Z1323⟩,⟨Z2211,(R (R Z6296 u16 16) u80 80),Z2211,Z2211⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 Z486 76),Z4539,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1493 93),(R Z5512 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6432,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3527,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4814 u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1730,(R (R Z5663 u91 91) u102 102),Z1730,Z1730⟩,⟨(R u113 Z2555 113),Z6636,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3760,Z7525,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4144 u91 91),Z7690,(R u1 Z90 1)⟩,⟨Z1158,(R Z5134 u91 91),Z1158,Z1158⟩,⟨Z1948,(R (R Z6042 u16 16) u80 80),Z1948,Z1948⟩,⟨Z2871,Z6863,Z2871,Z2871⟩⟩,⟨⟨Z331,Z4380,(R (R Z7817 u64 64) u104 104),Z331⟩,⟨Z1354,(R Z5279 u102 102),Z1354,Z1354⟩,⟨Z2243,(R (R Z6321 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3310,Z7224,Z3310,Z3310⟩⟩,⟨⟨(R u76 Z545 76),(R Z4598 u102 102),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5537,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6474 u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3591,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4840 u91 91) u102 102),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1789,(R Z5710 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2612 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3826,(R Z7575 u88 88),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4175,Z7720,(R u65 Z130 65)⟩,⟨(R Z1199 u88 88),(R Z5172 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2042,Z6078,Z2042,Z2042⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z359,Z4451,Z359,Z359⟩,⟨Z1385,(R Z5431 u91 91),Z1385,Z1385⟩,⟨(R u45 Z2297 45),Z6350,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3337,Z7343,Z3337,Z3337⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4693,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1567 29),(R Z5588 u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2495 49),Z6536,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3642,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u20 Z999 20),(R Z4883 u106 106),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1823,(R Z5757 u102 102),Z1823,Z1823⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z6791 u16 16) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3876,(R Z7610 u104 104),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3998,(R Z7649 u88 88),(R u65 Z27 65)⟩,⟨Z1096,Z5092,Z1096,Z1096⟩,⟨Z1848,(R (R Z5972 u16 16) u80 80),Z1848,Z1848⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z6823 u88 88),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z247,(R Z4226 u106 106),Z7757,Z247⟩,⟨Z1221,Z5229,Z1221,Z1221⟩,⟨Z2156,(R Z6188 u88 88),Z2156,Z2156⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6992,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4516,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1475 29),Z5468,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2325 109),(R Z6404 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3460,(R (R Z7412 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R Z745 u16 16),Z4780,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5632 u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),(R Z6604 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3719,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4036,(R Z7673 u88 88),(R u1 Z45 1)⟩,⟨Z1141,Z5117,Z1141,Z1141⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6006,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2847,Z6849,Z2847,Z2847⟩⟩,⟨⟨(R Z295 u102 102),(R Z4334 u102 102),(R Z7797 u104 104),(R Z295 u102 102)⟩,⟨Z1330,(R Z5254 u91 91),Z1330,Z1330⟩,⟨Z2220,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2220,Z2220⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7117 u64 64) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4561 u106 106),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1497 93),Z5517,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,Z6444,Z2382,Z2382⟩,⟨Z3536,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4819 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R Z5668 u91 91),Z1736,Z1736⟩,⟨Z2575,Z6658,Z2575,Z2575⟩,⟨Z3764,Z7553,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4152,Z7699,(R u1 Z101 1)⟩,⟨Z1169,Z5142,Z1169,Z1169⟩,⟨(R u103 Z2016 103),Z6050,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6871,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z336 103),Z4398,Z7821,(R u103 Z336 103)⟩,⟨Z1358,(R Z5293 u106 106),Z1358,Z1358⟩,⟨(R u60 Z2248 60),(R (R Z6328 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7250,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z564 u91 91),(R Z4607 u102 102),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1529 93),Z5546,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6484 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3613,(R (R Z7450 u16 16) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R Z985 u84 84),(R Z4845 u91 91),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1798 103),(R Z5719 u102 102),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2616 113),(R Z6771 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3854,Z7579,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4196,(R Z7731 u64 64),(R Z163 u12 12)⟩,⟨Z1205,Z5179,Z1205,Z1205⟩,⟨Z2046,Z6092,Z2046,Z2046⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z6943 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z366,(R Z4470 u91 91),Z366,Z366⟩,⟨(R u60 Z1417 60),Z5437,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2303 45),Z6360,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3353,(R Z7362 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4756 u91 91),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1582 93),(R Z5593 u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),Z6544,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3651,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z1003 20),Z4894,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1827,Z5774,Z1827,Z1827⟩,⟨(R u113 Z2708 113),Z6799,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3880,Z7620,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R Z7632 u64 64),(R u1 Z4 1)⟩,⟨(R u20 Z1008 20),Z5062,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1832,(R (R Z5798 u102 102) u106 106),Z1832,Z1832⟩,⟨(R u62 Z2749 62),Z6809,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z180,Z4204,(R Z7740 u64 64),Z180⟩,⟨Z1210,Z5211,Z1210,Z1210⟩,⟨(R Z2051 u39 39),Z6130,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2999,(R Z6959 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4480 u91 91) u102 102),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u60 Z1426 60),(R (R Z5445 u91 91) u102 102),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),Z6376,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3395,(R (R Z7398 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z671,Z4763,Z671,Z671⟩,⟨(R Z1628 u64 64),Z5602,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2512 113),Z6554,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3675,(R (R Z7474 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4014 u102 102),(R (R Z7660 u88 88) u104 104),(R u65 Z32 65)⟩,⟨Z1111,Z5098,Z1111,Z1111⟩,⟨Z1859,(R Z5982 u88 88),Z1859,Z1859⟩,⟨(R u103 Z2816 103),(R Z6831 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z263,Z4235,(R Z7771 u104 104),Z263⟩,⟨(R u93 Z1299 93),(R Z5238 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2162,Z6224,Z2162,Z2162⟩,⟨(R u60 Z3061 60),Z7034,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z466,(R Z4528 u106 106),Z466,Z466⟩,⟨(R u93 Z1486 93),(R Z5488 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),(R Z6418 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3489,(R (R Z7419 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z771 u80 80),Z4803,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5643,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6616 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3737,(R Z7500 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4134,(R Z7683 u88 88),(R u65 Z66 65)⟩,⟨Z1146,Z5123,Z1146,Z1146⟩,⟨Z1936,Z6020,Z1936,Z1936⟩,⟨Z2859,(R Z6855 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z300,Z4354,(R Z7806 u104 104),Z300⟩,⟨Z1342,Z5263,Z1342,Z1342⟩,⟨Z2236,(R (R Z6310 u16 16) u80 80),Z2236,Z2236⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7192 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z530,Z4571,Z530,Z530⟩,⟨(R u29 Z1502 29),(R Z5526 u91 91),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),(R Z6458 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3566,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3566,Z3566⟩⟩,⟨⟨Z926,Z4828,Z926,Z926⟩,⟨(R Z1761 u102 102),(R (R Z5687 u91 91) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2588 49),Z6680,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3774,(R Z7565 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4163 u106 106),(R Z7708 u104 104),(R u65 Z117 65)⟩,⟨Z1191,Z5151,Z1191,Z1191⟩,⟨(R (R u103 Z2024 103) u104 104),Z6062,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u113 Z2928 113),(R Z6900 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4422 u91 91),(R Z7836 u64 64),(R u103 Z344 103)⟩,⟨Z1374,Z5418,Z1374,Z1374⟩,⟨(R u60 Z2259 60),(R (R Z6338 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3320,(R (R Z7305 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z601 76),(R Z4655 u106 106),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1554 29),(R Z5566 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2473,Z6496,Z2473,Z2473⟩,⟨Z3619,(R (R Z7455 u16 16) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u20 Z992 20),Z4855,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u103 Z1810 103),(R Z5734 u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u60 (R u20 Z2646 20) 60),(R (R Z6783 u16 16) u80 80),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,⟨Z3863,(R Z7587 u64 64),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3982,(R Z7640 u88 88),(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),Z5067,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1836,(R Z5838 u106 106),Z1836,Z1836⟩,⟨Z2757,Z6816,Z2757,Z2757⟩⟩,⟨⟨Z194,Z4210,(R Z7744 u104 104),Z194⟩,⟨(R u20 Z1214 20),Z5217,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2122 109),Z6158,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3007 60),(R Z6971 u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4491 u91 91),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R (R (R Z1461 u84 84) u91 91) u124 124),(R Z5450 u91 91),(R (R (R Z1461 u84 84) u91 91) u124 124),(R (R (R Z1461 u84 84) u91 91) u124 124)⟩,⟨(R u109 Z2318 109),Z6384,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3427,(R (R Z7404 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z696,Z4771,Z696,Z696⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5610 u106 106),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6570 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3691,(R (R Z7480 u16 16) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4027,(R (R Z7665 u88 88) u104 104),(R u1 Z37 1)⟩,⟨Z1119,Z5105,Z1119,Z1119⟩,⟨(R Z1866 u104 104),Z5990,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u103 Z2832 103),Z6841,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z276,Z4316,Z7776,Z276⟩,⟨Z1315,Z5243,Z1315,Z1315⟩,⟨Z2199,Z6270,Z2199,Z2199⟩,⟨(R u60 Z3068 60),(R (R Z7078 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z479,Z4535,Z479,Z479⟩,⟨(R u93 Z1490 93),Z5499,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6426,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3506,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z776,Z4808,Z776,Z776⟩,⟨Z1712,(R Z5657 u91 91),Z1712,Z1712⟩,⟨(R u113 Z2552 113),(R Z6624 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3756,(R (R Z7511 u64 64) u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4139,(R (R Z7687 u64 64) u88 88),(R u65 Z70 65)⟩,⟨Z1152,(R (R Z5131 u91 91) u106 106),Z1152,Z1152⟩,⟨Z1945,Z6032,Z1945,Z1945⟩,⟨(R Z2866 u64 64),(R Z6859 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z328,(R Z4376 u91 91),(R Z7813 u104 104),Z328⟩,⟨Z1347,Z5272,Z1347,Z1347⟩,⟨Z2240,(R (R Z6316 u16 16) u80 80),Z2240,Z2240⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7200 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4594 u102 102) u106 106),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1506 29),(R Z5533 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),(R Z6468 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3578,(R (R Z7442 u16 16) u80 80),Z3578,Z3578⟩⟩,⟨⟨(R Z932 u84 84),Z4834,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1786 u39 39),(R Z5694 u91 91),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2603 113),(R Z6710 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3818,(R (R Z7570 u88 88) u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4168,Z7712,(R u65 Z127 65)⟩,⟨(R Z1196 u88 88),(R Z5159 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6072 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2942,Z6910,Z2942,Z2942⟩⟩,⟨⟨Z353,(R Z4442 u106 106),Z353,Z353⟩,⟨Z1382,(R Z5424 u106 106),Z1382,Z1382⟩,⟨(R u76 Z2277 76),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3331,(R Z7336 u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z611 76),Z4676,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1564 29),Z5573,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6512,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3635,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3635,Z3635⟩⟩,⟨⟨(R u20 Z996 20),Z4864,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1820,(R (R Z5754 u102 102) u106 106),Z1820,Z1820⟩,⟨(R Z2675 u124 124),(R (R Z6787 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3873,(R Z7597 u104 104),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3992,(R (R Z7644 u88 88) u104 104),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z5089,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1842,Z5954,Z1842,Z1842⟩,⟨(R Z2782 u126 126),(R Z6820 u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z4216,Z7751,(R u65 Z232 65)⟩,⟨(R u20 Z1218 20),Z5225,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2150,Z6178,Z2150,Z2150⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R Z6979 u88 88),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4496 u91 91),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1471 29),Z5459,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2322 109),Z6396,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3455,(R (R Z7409 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R Z721 u80 80),(R Z4775 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1654 u88 88),(R Z5619 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2521 113),Z6580,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3715,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4032,(R Z7669 u88 88),(R u1 Z42 1)⟩,⟨Z1138,Z5110,Z1138,Z1138⟩,⟨(R Z1870 u104 104),(R Z6000 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2843,Z6846,Z2843,Z2843⟩⟩,⟨⟨Z287,Z4326,(R Z7786 u64 64),Z287⟩,⟨Z1327,(R (R Z5251 u91 91) u106 106),Z1327,Z1327⟩,⟨Z2212,(R (R Z6298 u16 16) u80 80),Z2212,Z2212⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7106 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4553 u102 102),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1494 93),(R Z5514 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6436,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3528,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4815,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1733,(R (R Z5665 u91 91) u106 106),Z1733,Z1733⟩,⟨(R u113 Z2556 113),Z6644,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3761,Z7528,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4146,Z7691,(R u1 Z91 1)⟩,⟨Z1161,Z5138,Z1161,Z1161⟩,⟨Z1949,(R (R Z6044 u16 16) u80 80),Z1949,Z1949⟩,⟨Z2877,Z6864,Z2877,Z2877⟩⟩,⟨⟨(R u103 Z333 103),(R Z4386 u102 102),Z7818,(R u103 Z333 103)⟩,⟨Z1355,(R Z5280 u102 102),Z1355,Z1355⟩,⟨Z2244,(R (R Z6322 u16 16) u80 80),Z2244,Z2244⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z7229 u88 88),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4599 u102 102),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5542 u102 102),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2435,(R Z6476 u88 88),Z2435,Z2435⟩,⟨Z3594,(R (R Z7446 u16 16) u80 80),Z3594,Z3594⟩⟩,⟨⟨Z962,(R (R Z4842 u91 91) u106 106),Z962,Z962⟩,⟨(R Z1791 u39 39),Z5711,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2613 113),(R Z6736 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3827,(R Z7576 u88 88),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z139,Z4176,Z7721,Z139⟩,⟨(R u20 Z1202 20),(R Z5173 u106 106),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2043,Z6080,Z2043,Z2043⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z6936 u16 16) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z360,Z4452,Z360,Z360⟩,⟨Z1413,Z5432,Z1413,Z1413⟩,⟨(R u45 Z2299 45),Z6352,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,(R Z7345 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4751,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5589 u91 91) u102 102),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2498 49),(R Z6538 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3644,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u20 Z1000 20),(R Z4884 u106 106),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1824,(R Z5768 u106 106),Z1824,Z1824⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3877,Z7612,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4006,(R Z7650 u88 88),(R u65 Z28 65)⟩,⟨Z1099,(R Z5093 u102 102),Z1099,Z1099⟩,⟨Z1852,Z5974,Z1852,Z1852⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z6826 u88 88),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z255,(R Z4227 u106 106),Z7759,Z255⟩,⟨Z1254,Z5230,Z1254,Z1254⟩,⟨Z2157,(R Z6202 u104 104),Z2157,Z2157⟩,⟨(R u60 Z3054 60),Z6994,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4518 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1477 29),(R (R Z5474 u102 102) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),Z6406,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R Z746 u16 16),Z4799,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5633 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),(R Z6606 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3722,Z7490,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4122,(R Z7674 u88 88),(R u65 Z62 65)⟩,⟨(R Z1142 u88 88),(R Z5118 u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6008,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2850,Z6850,Z2850,Z2850⟩⟩,⟨⟨(R Z296 u102 102),(R Z4336 u102 102),(R Z7798 u104 104),(R Z296 u102 102)⟩,⟨Z1333,Z5258,Z1333,Z1333⟩,⟨Z2223,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2223,Z2223⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7151 u64 64) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4563 u106 106),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1498 93),(R Z5521 u91 91),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),(R Z6448 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3538,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4821,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,(R (R (R Z5673 u91 91) u102 102) u106 106),Z1737,Z1737⟩,⟨(R u49 Z2576 49),Z6660,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3765,Z7554,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4154 u102 102),Z7703,(R u1 Z102 1)⟩,⟨Z1170,Z5143,Z1170,Z1170⟩,⟨(R u103 Z2019 103),Z6052,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6872,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z340,Z4400,Z7823,Z340⟩,⟨Z1359,(R Z5294 u106 106),Z1359,Z1359⟩,⟨(R u60 Z2250 60),(R (R Z6330 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7280,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4608 u102 102),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1531 93),(R (R Z5552 u102 102) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6488 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3614,(R (R Z7451 u16 16) u80 80),Z3614,Z3614⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z4849,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1799,(R Z5720 u102 102),Z1799,Z1799⟩,⟨(R u113 Z2617 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3858,(R Z7580 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4198,Z7734,(R u76 Z172 76)⟩,⟨(R u20 Z1206 20),Z5183,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2047,Z6096,Z2047,Z2047⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z6944 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z369,(R Z4471 u91 91),Z369,Z369⟩,⟨(R u20 Z1418 20),Z5438,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2305 45),Z6362,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3359,Z7367,Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4757,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1593 93),(R Z5594 u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z6546,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3652,(R (R Z7468 u16 16) u80 80),Z3652,Z3652⟩⟩,⟨⟨(R u20 Z1004 20),Z5058,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1828,Z5775,Z1828,Z1828⟩,⟨Z2731,Z6803,Z2731,Z2731⟩,⟨Z3881,(R Z7622 u64 64),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R Z7633 u88 88),(R u1 Z6 1)⟩,⟨(R u20 Z1009 20),Z5063,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1833,(R Z5802 u102 102),Z1833,Z1833⟩,⟨Z2750,(R Z6810 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u76 Z182 76),(R Z4206 u91 91),(R Z7741 u104 104),(R u76 Z182 76)⟩,⟨Z1211,Z5212,Z1211,Z1211⟩,⟨(R Z2053 u39 39),(R Z6138 u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u60 Z3002 60),Z6961,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4487 u91 91) u106 106),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z5447 u91 91) u106 106),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2315 109),Z6378,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3413,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R Z692 u16 16),Z4764,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5603,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z6560,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3677,(R (R Z7476 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4016 u102 102),(R (R Z7661 u88 88) u104 104),(R u65 Z34 65)⟩,⟨Z1114,Z5102,Z1114,Z1114⟩,⟨Z1860,(R Z5984 u88 88),Z1860,Z1860⟩,⟨(R u103 Z2819 103),Z6837,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z265,Z4239,(R Z7772 u104 104),Z265⟩,⟨(R Z1304 u91 91),(R Z5240 u106 106),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2189,(R (R Z6236 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u60 Z3062 60),(R (R Z7069 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z469,Z4531,Z469,Z469⟩,⟨(R u93 Z1487 93),(R Z5489 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6420 u104 104),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3495,(R (R Z7420 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z772 u80 80),(R Z4804 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5653 u91 91),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6618 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3738,(R Z7501 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4135,(R (R Z7684 u64 64) u88 88),(R u65 Z67 65)⟩,⟨(R Z1147 u88 88),(R Z5127 u91 91),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1937,Z6024,Z1937,Z1937⟩,⟨(R Z2862 u64 64),(R Z6856 u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z308,Z4356,(R (R Z7807 u64 64) u104 104),Z308⟩,⟨Z1344,Z5264,Z1344,Z1344⟩,⟨Z2237,(R (R Z6312 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7193 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z531,Z4572,Z531,Z531⟩,⟨(R u29 Z1503 29),(R Z5527 u91 91),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6460 u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3572,(R (R Z7437 u16 16) u80 80),Z3572,Z3572⟩⟩,⟨⟨Z927,(R Z4829 u102 102),Z927,Z927⟩,⟨(R Z1762 u106 106),(R (R Z5688 u91 91) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2590 49),Z6704,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3810,(R Z7566 u64 64),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4164 u106 106),(R Z7709 u104 104),(R u65 Z118 65)⟩,⟨Z1192,Z5152,Z1192,Z1192⟩,⟨(R (R u103 Z2025 103) u104 104),Z6064,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u113 Z2933 113),Z6904,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4426,Z7840,(R u103 Z345 103)⟩,⟨Z1376,(R Z5419 u91 91),Z1376,Z1376⟩,⟨(R Z2264 u12 12),(R (R Z6340 u16 16) u80 80),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3321,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z605 76),(R Z4656 u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1555 29),(R Z5567 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6502 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3620,(R (R Z7456 u16 16) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u20 Z993 20),(R Z4859 u102 102),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1815,Z5738,Z1815,Z1815⟩,⟨(R u60 (R u20 Z2648 20) 60),(R (R Z6784 u16 16) u80 80),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,⟨Z3864,(R Z7589 u104 104),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3983,(R Z7641 u88 88),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z5068,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,(R Z5839 u106 106),Z1837,Z1837⟩,⟨Z2764,(R Z6817 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z195 1),Z4211,(R Z7745 u104 104),(R u1 Z195 1)⟩,⟨Z1215,Z5222,Z1215,Z1215⟩,⟨(R u109 Z2128 109),(R Z6168 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3009 60),(R Z6972 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4492 u91 91),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 Z1468 29),(R Z5455 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z6386,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3451,(R (R Z7405 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R Z718 u80 80),(R Z4772 u91 91),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1639,Z5612,Z1639,Z1639⟩,⟨(R u113 Z2517 113),(R Z6572 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3707,(R (R Z7481 u16 16) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4028,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u1 Z39 1)⟩,⟨Z1120,(R Z5106 u102 102),Z1120,Z1120⟩,⟨(R Z1867 u104 104),Z5992,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2835 u127 127),Z6842,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z281,Z4318,Z7779,Z281⟩,⟨Z1316,(R Z5247 u91 91),Z1316,Z1316⟩,⟨Z2209,(R (R Z6293 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u60 Z3072 60),(R (R Z7079 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z480 u12 12),Z4536,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1491 93),(R Z5509 u91 91),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z6428,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3508,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3508,Z3508⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4809,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,(R Z5658 u91 91),Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z6630,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3758,Z7519,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4142 u91 91),Z7688,(R u65 Z71 65)⟩,⟨Z1154,(R Z5132 u91 91),Z1154,Z1154⟩,⟨Z1946,Z6034,Z1946,Z1946⟩,⟨Z2867,(R Z6860 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z329,Z4378,(R Z7815 u104 104),Z329⟩,⟨Z1348,Z5273,Z1348,Z1348⟩,⟨Z2241,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2241,Z2241⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4595 u102 102) u106 106),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5535 u106 106),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6470 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3579,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3579,Z3579⟩⟩,⟨⟨(R Z933 u84 84),(R Z4838 u91 91),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1787 u39 39),(R Z5698 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2604 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3821,(R Z7571 u88 88),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4170,Z7715,(R u65 Z128 65)⟩,⟨(R Z1197 u88 88),(R Z5160 u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2029 103),Z6074,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2946,(R (R Z6932 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z356,(R Z4444 u106 106),Z356,Z356⟩,⟨Z1383,Z5426,Z1383,Z1383⟩,⟨(R u76 Z2286 76),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3333,(R Z7340 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4679,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1565 29),Z5577,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6518,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3637,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z4869 u102 102) u106 106),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1821,(R Z5755 u102 102),Z1821,Z1821⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z6788 u16 16) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3874,Z7603,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3994,(R Z7645 u88 88),(R u65 Z25 65)⟩,⟨Z1091,(R Z5090 u91 91),Z1091,Z1091⟩,⟨Z1846,Z5962,Z1846,Z1846⟩,⟨(R Z2783 u102 102),(R (R Z6821 u88 88) u104 104),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4219 u102 102),Z7754,(R u65 Z233 65)⟩,⟨(R u20 Z1219 20),(R Z5226 u102 102),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2151,Z6182,Z2151,Z2151⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z6981 u64 64) u88 88),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4498 u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1473 29),(R Z5464 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),(R Z6398 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3456,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z722,(R Z4777 u106 106),Z722,Z722⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5620 u102 102),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2522,Z6584,Z2522,Z2522⟩,⟨Z3716,(R (R Z7486 u16 16) u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4034,(R Z7670 u88 88),(R u1 Z43 1)⟩,⟨Z1139,(R Z5115 u91 91),Z1139,Z1139⟩,⟨(R u45 Z1879 45),Z6002,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2844,(R Z6847 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z290,Z4327,Z7794,Z290⟩,⟨Z1328,(R Z5252 u91 91),Z1328,Z1328⟩,⟨Z2215,(R (R Z6300 u16 16) u80 80),Z2215,Z2215⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7107 u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z491,(R Z4555 u102 102),Z491,Z491⟩,⟨(R u93 Z1495 93),Z5515,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),Z6438,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3530,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3530,Z3530⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4816,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1734,(R Z5666 u91 91),Z1734,Z1734⟩,⟨(R u113 Z2557 113),Z6648,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3762,Z7546,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4147,(R Z7697 u104 104),(R u1 Z92 1)⟩,⟨Z1164,(R Z5139 u102 102),Z1164,Z1164⟩,⟨Z1950,Z6046,Z1950,Z1950⟩,⟨(R (R Z2889 u88 88) u104 104),Z6866,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z334,(R Z4388 u102 102),Z7819,Z334⟩,⟨Z1356,(R Z5281 u102 102),Z1356,Z1356⟩,⟨(R u60 Z2245 60),(R (R Z6324 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7231 u88 88),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z551,(R Z4600 u102 102),Z551,Z551⟩,⟨(R u93 Z1527 93),(R Z5544 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2440,(R Z6480 u88 88),Z2440,Z2440⟩,⟨Z3595,(R (R Z7447 u16 16) u80 80),Z3595,Z3595⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R Z4843 u91 91),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R u103 Z1796 103),Z5712,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2614 113),Z6769,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3829,(R (R Z7577 u64 64) u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z141,Z4194,(R Z7722 u64 64),Z141⟩,⟨Z1203,(R Z5174 u106 106),Z1203,Z1203⟩,⟨Z2044,Z6082,Z2044,Z2044⟩,⟨(R u60 Z2962 60),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z363,Z4453,Z363,Z363⟩,⟨Z1414,(R Z5434 u102 102),Z1414,Z1414⟩,⟨(R u45 Z2301 45),(R Z6354 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3351,Z7353,Z3351,Z3351⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4753,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5591 u91 91) u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2505 49),(R Z6540 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3645,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u20 Z1001 20),(R Z4885 u106 106),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1825,(R Z5769 u106 106),Z1825,Z1825⟩,⟨(R (R Z2680 u84 84) u124 124),Z6795,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3878,Z7615,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4007,(R (R Z7652 u88 88) u104 104),(R u65 Z29 65)⟩,⟨Z1102,(R Z5095 u106 106),Z1102,Z1102⟩,⟨Z1853,Z5976,Z1853,Z1853⟩,⟨Z2787,(R (R Z6828 u64 64) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z256,(R Z4228 u106 106),(R Z7767 u64 64),Z256⟩,⟨(R u29 Z1255 29),(R Z5235 u91 91),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2158,Z6206,Z2158,Z2158⟩,⟨(R u60 Z3055 60),Z6995,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z455,(R Z4520 u102 102),Z455,Z455⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5475 u102 102),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2328 109),Z6408,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3464,(R (R Z7416 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R Z747 u16 16),Z4800,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5634 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6608 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3726,Z7494,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4123,(R Z7675 u88 88),(R u65 Z63 65)⟩,⟨(R Z1143 u88 88),(R Z5120 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1925,Z6012,Z1925,Z1925⟩,⟨Z2852,Z6851,Z2852,Z2852⟩⟩,⟨⟨(R Z297 u102 102),(R Z4342 u106 106),(R Z7800 u104 104),(R Z297 u102 102)⟩,⟨Z1335,(R Z5259 u102 102),Z1335,Z1335⟩,⟨Z2224,(R (R Z6306 u16 16) u80 80),Z2224,Z2224⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7169 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z502,(R Z4564 u106 106),Z502,Z502⟩,⟨(R u93 Z1499 93),(R Z5522 u91 91),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6450 u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3540,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3540,Z3540⟩⟩,⟨⟨Z883,Z4822,Z883,Z883⟩,⟨Z1754,(R (R Z5674 u91 91) u102 102),Z1754,Z1754⟩,⟨(R u49 Z2578 49),Z6664,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3767,Z7558,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4155 u102 102),(R Z7705 u104 104),(R u1 Z104 1)⟩,⟨Z1171,Z5144,Z1171,Z1171⟩,⟨(R u103 Z2021 103),(R Z6054 u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2895 49),(R Z6873 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4402,Z7830,(R u103 Z341 103)⟩,⟨Z1363,Z5298,Z1363,Z1363⟩,⟨Z2253,(R (R Z6332 u16 16) u80 80),Z2253,Z2253⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7298 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4651 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1532 93),(R Z5553 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6490 u64 64) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3615,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3615,Z3615⟩⟩,⟨⟨(R Z988 u91 91),(R Z4850 u102 102),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1800,(R Z5721 u102 102),Z1800,Z1800⟩,⟨Z2626,(R (R Z6780 u16 16) u80 80),Z2626,Z2626⟩,⟨Z3859,Z7582,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z174,Z4200,Z7736,Z174⟩,⟨(R u20 Z1207 20),Z5208,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2048,(R (R Z6110 u16 16) u80 80),Z2048,Z2048⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z372,(R Z4472 u91 91),Z372,Z372⟩,⟨(R u60 Z1420 60),Z5439,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2306 45),Z6364,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3382,Z7380,Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4758,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5598,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2509 113),Z6548,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3654,(R (R Z7471 u16 16) u80 80),Z3654,Z3654⟩⟩,⟨⟨(R u20 Z1005 20),Z5059,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1829,Z5779,Z1829,Z1829⟩,⟨Z2734,(R Z6805 u64 64),Z2734,Z2734⟩,⟨Z3882,(R Z7629 u64 64),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3979,(R (R Z7635 u88 88) u104 104),(R u1 Z18 1)⟩,⟨(R u20 Z1014 20),(R Z5064 u102 102),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1834,(R Z5803 u102 102),Z1834,Z1834⟩,⟨(R u62 Z2751 62),Z6811,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4207 u91 91),(R Z7742 u104 104),(R u76 Z185 76)⟩,⟨(R u20 Z1212 20),(R Z5213 u102 102),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u45 Z2084 45),Z6146,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6963 u104 104),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z380,(R (R Z4488 u91 91) u106 106),Z380,Z380⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5448 u91 91),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2316 109),Z6380,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3417,(R (R Z7400 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z694 u16 16),Z4769,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5604,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z6562,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3689,(R (R Z7477 u16 16) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,(R Z4023 u106 106),(R (R Z7662 u88 88) u104 104),Z35⟩,⟨Z1116,(R Z5103 u91 91),Z1116,Z1116⟩,⟨Z1864,Z5986,Z1864,Z1864⟩,⟨(R u103 Z2823 103),(R Z6838 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z267,Z4240,(R Z7773 u104 104),Z267⟩,⟨Z1307,Z5241,Z1307,Z1307⟩,⟨Z2197,Z6240,Z2197,Z2197⟩,⟨(R u60 Z3066 60),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z476,Z4532,Z476,Z476⟩,⟨(R u93 Z1488 93),(R Z5490 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2333 45),Z6422,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3500,(R (R Z7421 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z773 u80 80),(R Z4806 u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5654 u91 91) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6620 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3739,(R Z7505 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4136,(R Z7685 u88 88),(R u65 Z68 65)⟩,⟨Z1148,(R Z5128 u91 91),Z1148,Z1148⟩,⟨Z1940,(R Z6026 u64 64),Z1940,Z1940⟩,⟨(R Z2864 u64 64),(R Z6857 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z317,Z4370,(R Z7808 u104 104),Z317⟩,⟨Z1345,(R Z5268 u102 102),Z1345,Z1345⟩,⟨Z2238,(R (R Z6313 u16 16) u80 80),Z2238,Z2238⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7195 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z534 u12 12),Z4575,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5528 u91 91),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2409 109),(R (R Z6462 u88 88) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3575,(R (R Z7438 u16 16) u80 80),Z3575,Z3575⟩⟩,⟨⟨(R Z930 u84 84),(R Z4831 u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5689 u91 91) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2591 49),(R Z6708 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3811,(R Z7567 u88 88),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4165,(R Z7710 u104 104),(R u65 Z125 65)⟩,⟨Z1193,Z5153,Z1193,Z1193⟩,⟨(R (R u103 Z2026 103) u104 104),Z6066,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u113 Z2934 113),Z6907,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4429,(R Z7842 u64 64),(R u103 Z346 103)⟩,⟨Z1380,Z5420,Z1380,Z1380⟩,⟨Z2273,(R (R Z6342 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3323,Z7330,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z606 76),(R Z4659 u106 106),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1556 29),(R Z5568 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2484 u80 80),(R Z6504 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3632,(R (R Z7458 u16 16) u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u20 Z994 20),(R Z4861 u106 106),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1818,Z5739,Z1818,Z1818⟩,⟨Z2660,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2660,Z2660⟩,⟨Z3866,Z7591,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3984,(R (R Z7642 u64 64) u88 88),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),Z5069,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,(R Z5843 u106 106),Z1838,Z1838⟩,⟨Z2773,(R Z6818 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z221 65),Z4212,(R Z7746 u104 104),(R u65 Z221 65)⟩,⟨Z1216,(R Z5223 u91 91),Z1216,Z1216⟩,⟨(R Z2133 u106 106),(R (R Z6173 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3018 63),(R (R Z6974 u88 88) u104 104),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4493 u91 91),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1469 29),(R Z5457 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),Z6388,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3452,(R (R Z7406 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z719 u80 80),Z4773,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1645,Z5613,Z1645,Z1645⟩,⟨(R u113 Z2518 113),Z6576,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3708,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4029,(R Z7667 u88 88),(R u1 Z40 1)⟩,⟨Z1127,(R Z5108 u106 106),Z1127,Z1127⟩,⟨Z1868,Z5996,Z1868,Z1868⟩,⟨Z2840,Z6843,Z2840,Z2840⟩⟩,⟨⟨Z284,(R Z4322 u91 91),Z7782,Z284⟩,⟨Z1321,(R Z5248 u91 91),Z1321,Z1321⟩,⟨Z2210,(R (R Z6294 u16 16) u80 80),Z2210,Z2210⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7080 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z483 u12 12),Z4538,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1492 93),Z5510,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6430,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3512,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4813,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1729,(R Z5659 u91 91),Z1729,Z1729⟩,⟨(R u113 Z2554 113),Z6632,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3759,(R Z7521 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z88,(R Z4143 u91 91),(R Z7689 u104 104),Z88⟩,⟨Z1155,(R Z5133 u91 91),Z1155,Z1155⟩,⟨Z1947,Z6036,Z1947,Z1947⟩,⟨Z2868,(R Z6861 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u103 Z330 103),Z4379,(R (R Z7816 u64 64) u104 104),(R u103 Z330 103)⟩,⟨Z1353,(R (R Z5278 u102 102) u106 106),Z1353,Z1353⟩,⟨Z2242,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2242,Z2242⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7220,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4596 u102 102) u106 106),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1508 29),Z5536,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),(R Z6472 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3589,(R (R Z7444 u16 16) u80 80),Z3589,Z3589⟩⟩,⟨⟨Z936,(R Z4839 u91 91),Z936,Z936⟩,⟨(R Z1788 u39 39),(R Z5708 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2605 113),(R Z6719 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3823,(R Z7572 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4171,Z7716,(R u65 Z129 65)⟩,⟨(R Z1198 u88 88),(R Z5161 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2041,Z6076,Z2041,Z2041⟩,⟨(R u62 Z2952 62),(R (R Z6933 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z357,Z4446,Z357,Z357⟩,⟨Z1384,Z5427,Z1384,Z1384⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3335,(R (R Z7342 u64 64) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4680,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5587 u91 91),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2490 49),Z6534,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3639,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u20 Z998 20),(R Z4872 u102 102),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1822,(R Z5756 u102 102),Z1822,Z1822⟩,⟨(R Z2677 u84 84),(R (R Z6790 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3875,(R Z7606 u104 104),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R Z7646 u88 88),(R u65 Z26 65)⟩,⟨Z1095,Z5091,Z1095,Z1095⟩,⟨Z1847,(R (R Z5970 u16 16) u80 80),Z1847,Z1847⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z6822 u88 88),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z244,(R Z4220 u102 102),Z7756,Z244⟩,⟨(R u20 Z1220 20),(R Z5228 u106 106),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2152,Z6184,Z2152,Z2152⟩,⟨(R (R Z3049 u91 91) u124 124),(R Z6984 u104 104),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4515,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1474 29),(R Z5466 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),(R Z6402 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3458,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z724,Z4779,Z724,Z724⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5621 u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),(R Z6600 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3718,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4035,(R Z7671 u88 88),(R u1 Z44 1)⟩,⟨Z1140,Z5116,Z1140,Z1140⟩,⟨(R u45 Z1880 45),Z6004,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2846,(R Z6848 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z294,Z4332,(R Z7795 u64 64),Z294⟩,⟨Z1329,(R Z5253 u91 91),Z1329,Z1329⟩,⟨Z2217,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2217,Z2217⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7112 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4556 u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1496 93),Z5516,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2381 u102 102) u106 106) u126 126),Z6440,(R (R (R Z2381 u102 102) u106 106) u126 126),(R (R (R Z2381 u102 102) u106 106) u126 126)⟩,⟨Z3531,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4817 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,(R Z5667 u91 91),Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z6656,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3763,Z7549,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4151,Z7698,(R u1 Z99 1)⟩,⟨Z1167,(R Z5141 u106 106),Z1167,Z1167⟩,⟨(R u103 Z2015 103),Z6048,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6869,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4396 u106 106),Z7820,(R u103 Z335 103)⟩,⟨Z1357,(R Z5292 u106 106),Z1357,Z1357⟩,⟨Z2247,(R (R Z6326 u16 16) u80 80),Z2247,Z2247⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z7235 u88 88),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z556,(R Z4603 u102 102),Z556,Z556⟩,⟨(R u93 Z1528 93),Z5545,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2456 u64 64),(R Z6482 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3596,(R (R Z7448 u16 16) u80 80),Z3596,Z3596⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R Z4844 u91 91),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R u103 Z1797 103),(R (R Z5718 u102 102) u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2615 113),Z6770,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3830,Z7578,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4195,Z7730,(R u20 Z160 20)⟩,⟨Z1204,Z5178,Z1204,Z1204⟩,⟨Z2045,Z6090,Z2045,Z2045⟩,⟨(R u62 Z2965 62),(R (R Z6941 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z365,Z4454,Z365,Z365⟩,⟨(R u20 Z1415 20),(R Z5436 u106 106),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2302 45),(R Z6356 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3352,(R Z7354 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4755,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1581 93),(R Z5592 u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6542,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3649,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u20 Z1002 20),Z4889,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1826,(R Z5770 u106 106),Z1826,Z1826⟩,⟨(R u49 Z2682 49),Z6796,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3879,Z7618,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4011,(R Z7653 u88 88),(R u65 Z30 65)⟩,⟨Z1107,Z5096,Z1107,Z1107⟩,⟨Z1854,Z5978,Z1854,Z1854⟩,⟨(R u63 Z2796 63),Z6829,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z261,Z4231,(R Z7769 u104 104),Z261⟩,⟨(R u93 Z1286 93),Z5236,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,Z6210,Z2159,Z2159⟩,⟨(R u60 Z3056 60),(R Z7011 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z459,(R Z4526 u106 106),Z459,Z459⟩,⟨(R u93 Z1484 93),(R Z5476 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z6410,Z2329,Z2329⟩,⟨Z3465,(R (R Z7417 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R Z748 u16 16),(R Z4801 u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5638,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6610 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3733,Z7497,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4124,(R (R Z7677 u64 64) u88 88),(R u65 Z64 65)⟩,⟨(R Z1144 u88 88),Z5121,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1930,Z6014,Z1930,Z1930⟩,⟨Z2853,Z6853,Z2853,Z2853⟩⟩,⟨⟨(R Z298 u102 102),Z4346,(R Z7803 u104 104),(R Z298 u102 102)⟩,⟨Z1336,(R Z5261 u106 106),Z1336,Z1336⟩,⟨Z2229,(R (R Z6308 u16 16) u80 80),Z2229,Z2229⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7176 u88 88),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z510 u106 106),Z4567,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1500,(R (R Z5523 u91 91) u102 102),Z1500,Z1500⟩,⟨(R u45 Z2386 45),(R Z6452 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3563,(R (R Z7434 u16 16) u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u20 Z894 20),(R Z4826 u91 91),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5675 u91 91) u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2586 49),Z6668,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3769,(R Z7560 u64 64),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4156 u102 102),(R Z7706 u104 104),(R u65 Z115 65)⟩,⟨Z1172,(R Z5148 u102 102),Z1172,Z1172⟩,⟨(R u103 Z2022 103),(R Z6056 u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2921 113),(R Z6883 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4403,(R Z7831 u64 64),(R u103 Z342 103)⟩,⟨Z1368,Z5299,Z1368,Z1368⟩,⟨(R u60 Z2254 60),(R (R Z6334 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3318,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z599 76),(R Z4652 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1534 93),(R Z5554 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6492 u64 64) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3617,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u20 Z990 20),(R Z4852 u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u103 Z1808 103),(R Z5732 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2628,Z2628⟩,⟨Z3860,Z7585,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4202,Z7738,(R u76 Z176 76)⟩,⟨(R u20 Z1208 20),Z5209,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2049,Z6120,Z2049,Z2049⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6947 u88 88),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4473 u91 91),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5443 u91 91),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6366,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3384,Z7395,Z3384,Z3384⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4759 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,(R Z5599 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z6550,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3671,(R (R Z7472 u16 16) u80 80),Z3671,Z3671⟩⟩,⟨⟨(R u20 Z1006 20),Z5060,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1830,(R (R Z5796 u102 102) u106 106),Z1830,Z1830⟩,⟨(R u62 Z2742 62),Z6807,(R u62 Z2742 62),(R u62 Z2742 62)⟩,⟨Z3883,Z7630,Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30507 ok30507)
