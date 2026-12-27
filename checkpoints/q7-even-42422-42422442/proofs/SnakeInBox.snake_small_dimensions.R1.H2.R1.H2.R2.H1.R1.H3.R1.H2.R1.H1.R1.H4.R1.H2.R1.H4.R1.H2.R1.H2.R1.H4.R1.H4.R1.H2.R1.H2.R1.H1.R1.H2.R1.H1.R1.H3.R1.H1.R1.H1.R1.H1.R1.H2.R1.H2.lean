import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s26124 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087719478) (lf 57349) (lf 57349)) (node (lf 3825541159) (lf 1008906378532012072) (lf 3825541159) (lf 3825541159)) (node (lf 48933166948361) (lf 140754334302278) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211047) (lf 129755660517446) (lf 7584211047) (lf 7584211047))) (node (node (lf 4899282953) (lf 774698303698042896) (lf 4899282953) (lf 4899282953)) (node (lf 3020234769) (lf 8265060179407863906358) (lf 3020234769) (lf 3020234769)) (node (lf 103367511432038939215151126) (lf 140746883858444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986667575)) (node (node (lf 79724123619464) (lf 112161729380396) (lf 79724123619464) (lf 79724123619464)) (node (lf 7010591510958326464662) (lf 747682759824424974) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778271) (lf 7305658333195195957270) (lf 778271) (lf 778271)) (lf 3391755)) (node (node (lf 1302683) (lf 15033172054) (lf 1302683) (lf 1302683)) (node (lf 532543) (lf 891802896575283236) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 9002758795676143108132) (lf 6912794663) (lf 6912794663)) (lf 3391835))) (node (node (node (lf 1597579) (lf 16107044931) (lf 1597579) (lf 1597579)) (node (lf 15772000427) (lf 1135023662652096552) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629957) (lf 1130533263338471512) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407344877742) (lf 17181638744) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 42334217707533) (lf 810727102998806544) (lf 42334217707533) (lf 42334217707533)) (node (lf 92487031301390908245950482) (lf 1008922871206690900) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 729161) (lf 91268994875406) (lf 729161) (lf 729161)) (lf 7852466233)) (node (node (lf 117110136283283) (lf 138550143057966) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543145) (lf 828747553519894548) (lf 4362543145) (lf 4362543145)) (node (lf 140752589652184) (lf 8781623039076013375510) (lf 140752589652184) (lf 140752589652184)) (lf 3309861)) (node (node (lf 2214846481) (lf 1134993975837786142) (lf 2214846481) (lf 2214846481)) (node (lf 11806208975238779568160) (lf 882796796832153638) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 108807456308923179341512744) (lf 1153055656032239652) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342691))) (node (node (node (lf 13221568645) (lf 107214598225974) (lf 13221568645) (lf 13221568645)) (node (lf 1062944631225090188) (lf 9298077842039919706156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 8781325793804024987656) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 9003056061838852423768) (lf 1990771) (lf 1990771))) (node (node (lf 918828891648401540) (lf 10603528222) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973740181) (lf 1130512367248523272) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827019) (lf 82473304375316) (lf 1827019) (lf 1827019)) (lf 9445872513900345131196)) (node (node (lf 100615985488019) (lf 12214517814) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 16845553686) (lf 1548467) (lf 1548467)) (node (lf 1925283) (lf 12348489760) (lf 1925283) (lf 1925283)) (lf 3506487)) (node (node (lf 1400995) (lf 7822284265248361283614) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 1130522266074546232) (lf 1728707) (lf 1728707)) (node (lf 68727060930637) (lf 107764488110136) (lf 68727060930637) (lf 68727060930637)) (lf 3408249))) (node (node (node (lf 4764917767) (lf 98965710602256) (lf 4764917767) (lf 4764917767)) (node (lf 855780147877691534) (lf 95663283617838) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771141) (lf 9002839845076273135624) (lf 134704738771141) (lf 134704738771141)) (lf 139104664576181)) (node (node (lf 6420178585566483398790) (lf 12080021544) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424767508519) (lf 747682759690207244) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101305045) (lf 135249863294996) (lf 15101305045) (lf 15101305045)) (lf 1157563658807279808)) (node (node (lf 5973155863) (lf 16107044936) (lf 5973155863) (lf 5973155863)) (node (lf 4362575925) (lf 1269792) (lf 4362575925) (lf 4362575925)) (node (lf 15638241445) (lf 15838576672) (lf 15638241445) (lf 15638241445)) (lf 3342663)) (node (node (lf 30239724216359) (lf 819750793317302312) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834057990151) (lf 1098986071620747332) (lf 47834057990151) (lf 47834057990151)) (node (lf 132507057823917) (lf 9003056044246666379320) (lf 132507057823917) (lf 132507057823917)) (lf 3506559)))) (node (node (node (node (lf 90119) (lf 589891) (lf 90119) (lf 90119)) (node (lf 57728185999399) (lf 112155286896680) (lf 57728185999399) (lf 57728185999399)) (node (lf 12101532535098123534344) (lf 16846225512) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449960527) (lf 17181491270) (lf 7449960527) (lf 7449960527))) (node (node (lf 79174032212100) (lf 79170072018960) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583670289) (lf 1080963973643943990) (lf 7583670289) (lf 7583670289)) (node (lf 53332287348821) (lf 127552744914956) (lf 53332287348821) (lf 53332287348821)) (lf 135805928259766)) (node (node (lf 1204243) (lf 123156845821996) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1130512367651176462) (lf 1515577) (lf 1515577)) (node (lf 1585320401457348696) (lf 7969822184643240591382) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211535)) (node (node (lf 18144022421519) (lf 138553498501216) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228243487) (lf 16845668388) (lf 4228243487) (lf 4228243487)) (node (lf 15638257831) (lf 107763145932836) (lf 15638257831) (lf 15638257831)) (lf 3375457))) (node (node (node (lf 872488965) (lf 107212987547678) (lf 872488965) (lf 872488965)) (node (lf 3020201997) (lf 1135030259721961512) (lf 3020201997) (lf 3020201997)) (node (lf 1062970472097464516) (lf 1071984265065775208) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211049) (lf 135255500439656) (lf 7584211049) (lf 7584211049))) (node (node (lf 95117487743115) (lf 8264961079325340647440) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282388627) (lf 698136016694919176) (lf 12282388627) (lf 12282388627)) (node (lf 15034163412) (lf 9076689875064563744782) (lf 15034163412) (lf 15034163412)) (lf 1693417238545760312)) (node (node (lf 116560313360530) (lf 112162266251316) (lf 116560313360530) (lf 116560313360530)) (node (lf 106115288719541) (lf 10403086356) (lf 106115288719541) (lf 106115288719541)) (node (lf 106994141370981130044981282) (lf 1153056754604359702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227943)) (node (node (lf 53328528793617) (lf 9297933719155262193694) (lf 53328528793617) (lf 53328528793617)) (node (lf 1153027620231151800) (lf 16845684774) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16108036326) (lf 1153029267886997542) (lf 16108036326) (lf 16108036326)) (lf 3342697))) (node (node (node (lf 11074183301) (lf 112163272900684) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 8855446056262632734764) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 882780298318970888) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 1153056759033544792) (lf 16577880275) (lf 16577880275))) (node (node (lf 43433863553039) (lf 100066161770526) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716973625493) (lf 1130531058946473992) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056403) (lf 140747420729364) (lf 2056403) (lf 2056403)) (lf 210014640652382)) (node (node (lf 100066162565266) (lf 12885491776) (lf 100066162565266) (lf 100066162565266)) (node (lf 1564851) (lf 1130534358420930582) (lf 1564851) (lf 1564851)) (node (lf 7852597349) (lf 140749836845088) (lf 7852597349) (lf 7852597349)) (lf 3375425)) (node (node (lf 88255274378863047984037892) (lf 86867190595614) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 1130534360702631992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 110016824881924623630630988) (lf 9076689898154307928120) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 112159850332176) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 1080959575597432878) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002018649834406084) (lf 7969885227341442498568) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104664330421)) (node (node (lf 783713206245908614) (lf 13690830888) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93696104703966975552176150) (lf 10403020812) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16980353237) (lf 738672804677025814) (lf 16980353237) (lf 16980353237)) (lf 3219847)) (node (node (lf 3825377289) (lf 13690912844) (lf 3825377289) (lf 3825377289)) (node (lf 8389107765) (lf 138003205521440) (lf 8389107765) (lf 8389107765)) (node (lf 16443547845) (lf 1044953867785797664) (lf 16443547845) (lf 16443547845)) (lf 3359055)) (node (node (lf 88859811120685952352403462) (lf 95663283355688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15436669122) (lf 13288128539) (lf 15436669122) (lf 15436669122)) (node (lf 139104127590605) (lf 1153056756886061112) (lf 139104127590605) (lf 139104127590605)) (lf 13087408144)))) (node (node (node (node (lf 1204357) (lf 639043) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 138546787188776) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 16846274670) (lf 13758980235) (lf 13758980235)) (node (lf 110620845065368920025317422) (lf 1153040265150922822) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1006739467) (lf 774698305979777040) (lf 1006739467) (lf 1006739467)) (node (lf 7583834129) (lf 105558888267840) (lf 7583834129) (lf 7583834129)) (node (lf 6510288983) (lf 1153040261258608652) (lf 6510288983) (lf 6510288983)) (lf 7986913385)) (node (node (lf 14161191059) (lf 100067235512366) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 1071941932995690510) (lf 4362543159) (lf 4362543159)) (node (lf 1585320401457315872) (lf 108861718052886) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359007)) (node (node (lf 86441664369572064459407374) (lf 810734797835272222) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 1130533259848810532) (lf 12953575599) (lf 12953575599)) (node (lf 16577781959) (lf 129753378816036) (lf 16577781959) (lf 16577781959)) (lf 3490145))) (node (node (node (lf 1409392645) (lf 138551552344104) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238057828838834188) (lf 7084360466799689891884) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 76974940848136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419363561) (lf 135255768875116) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 112709673787525) (lf 8855355968876922372112) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638464533) (lf 137997836353544) (lf 31339638464533) (lf 31339638464533)) (node (lf 680011) (lf 130851414065166) (lf 680011) (lf 680011)) (lf 2072701)) (node (node (lf 1237015) (lf 123157382692916) (lf 1237015) (lf 1237015)) (node (lf 12886417588) (lf 85222217744406) (lf 12886417588) (lf 12886417588)) (node (lf 1876163) (lf 1044925280483049504) (lf 1876163) (lf 1876163)) (lf 3457327)) (node (node (lf 6510092321) (lf 8264925058224903012382) (lf 6510092321) (lf 6510092321)) (node (lf 140750441906360) (lf 1071947981182058534) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315742795) (lf 127554489745446) (lf 7315742795) (lf 7315742795)) (lf 3309933))) (node (node (node (lf 1105927) (lf 138551552344142) (lf 1105927) (lf 1105927)) (node (lf 61026049777679) (lf 8264961095818015064110) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632852) (lf 1044909887320227848) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852679221)) (node (node (lf 81605370723245044590043142) (lf 10603839518) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 6936804533563976614036) (lf 140747891343368) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9224371956932425629850) (lf 7969822183543728963604) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224686305)) (node (node (lf 1543675913) (lf 12885606464) (lf 1543675913) (lf 1543675913)) (node (lf 1466539) (lf 90170355646496) (lf 1466539) (lf 1466539)) (node (lf 7315693637) (lf 140750642249760) (lf 7315693637) (lf 7315693637)) (lf 3178821)) (node (node (lf 125906229502117) (lf 810742494416699432) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276964839618) (lf 140749837656120) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 139104396091627) (lf 130854232637496) (lf 139104396091627) (lf 139104396091627)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 123154966773776) (lf 13355835527) (lf 13355835527)) (node (lf 7583686701) (lf 8264961099116549947444) (lf 7583686701) (lf 7583686701)) (node (lf 9003002017000365523092) (lf 130851011411976) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1135041812513849524)) (node (node (lf 1140973581) (lf 15033172008) (lf 1140973581) (lf 1140973581)) (node (lf 105015777091751) (lf 1062934733606715404) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338127) (lf 10066591766) (lf 6510338127) (lf 6510338127)) (lf 3449251)) (node (node (lf 5972959241) (lf 14227767374) (lf 5972959241) (lf 5972959241)) (node (lf 16980123837) (lf 17181138976) (lf 16980123837) (lf 16980123837)) (node (lf 7449944167) (lf 140751984590880) (lf 7449944167) (lf 7449944167)) (lf 3391829)) (node (node (lf 819750800901554310) (lf 864790088797028392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 126457193447558) (lf 1044943975603830854) (lf 126457193447558) (lf 126457193447558)) (node (lf 9298240007368016167116) (lf 129755526299716) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 10603749406)))) (node (node (node (node (lf 1204359) (lf 1597526) (lf 1204359) (lf 1204359)) (node (lf 7046766601) (lf 123151745400872) (lf 7046766601) (lf 7046766601)) (node (lf 12249124504285601153036) (lf 16846340214) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1080995317913796782) (lf 127557845188696) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 13624270987) (lf 783705505234534416) (lf 13624270987) (lf 13624270987)) (node (lf 11216124835161132302352) (lf 1135023662652096584) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 6510288981) (lf 9529720846) (lf 6510288981) (lf 6510288981)) (lf 7986815033)) (node (node (lf 1220629) (lf 116559910174766) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 137998641659924) (lf 4362543157) (lf 4362543157)) (node (lf 123709958095064) (lf 129752439291926) (lf 123709958095064) (lf 123709958095064)) (lf 3490079)) (node (node (lf 999886538786652302) (lf 86866653413406) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 1130538757407031332) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 17181212708) (lf 1908841) (lf 1908841)) (lf 3195235))) (node (node (node (lf 4630814725) (lf 1080971124496269356) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884133) (lf 8265006130714777223212) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197523471) (lf 7969660047360073564168) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507124990184) (lf 135256305746036) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 918813498284261508) (lf 1134986279256702992) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337380) (lf 1130494775062216712) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810635) (lf 9076870019049658892302) (lf 1810635) (lf 1810635)) (lf 141304224719085)) (node (node (lf 5838725143) (lf 12214403126) (lf 5838725143) (lf 5838725143)) (node (lf 516139) (lf 747682760361295894) (lf 516139) (lf 516139)) (node (lf 1892547) (lf 1044926379994693664) (lf 1892547) (lf 1892547)) (lf 3309873)) (node (node (lf 352291) (lf 8264961087021922041886) (lf 352291) (lf 352291)) (node (lf 680003) (lf 891813891691561016) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 8781695105466144456742) (lf 16040943819) (lf 16040943819)) (lf 3342703))) (node (node (node (lf 4764803079) (lf 86871082516496) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 864786791738638382) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704738771155) (lf 91268592222216) (lf 134704738771155) (lf 134704738771155)) (lf 7852564533)) (node (node (lf 96216999387271) (lf 131951999451166) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857884217955877012) (lf 698140415009931276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389402717) (lf 108861583835156) (lf 8389402717) (lf 8389402717)) (lf 141304157569248)) (node (node (lf 3825475607) (lf 13690830920) (lf 3825475607) (lf 3825475607)) (node (lf 2056363) (lf 138001057775648) (lf 2056363) (lf 2056363)) (node (lf 6778560549) (lf 1107994367903711264) (lf 6778560549) (lf 6778560549)) (lf 3162439)) (node (node (lf 1026915284114751620) (lf 918828887084204072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 972885282054144068) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127639725) (lf 8560262128882793775160) (lf 139104127639725) (lf 139104127639725)) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 6420178585559972954128) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362461201) (lf 9298167918430513791028) (lf 4362461201) (lf 4362461201)) (node (lf 65426915254295) (lf 8781623031379431981064) (lf 65426915254295) (lf 65426915254295)) (lf 974963)) (node (node (lf 2214731789) (lf 98967589650476) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669463) (lf 698139315632504846) (lf 135802102669463) (lf 135802102669463)) (node (lf 778327) (lf 1071939182068498454) (lf 778327) (lf 778327)) (lf 3211529)) (node (node (lf 10330573028833030750216) (lf 16912449614) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 1564735) (lf 828752501791981604) (lf 1564735) (lf 1564735)) (node (lf 7986864231) (lf 140753998102560) (lf 7986864231) (lf 7986864231)) (lf 3424599)) (node (node (lf 8486322024707295297670) (lf 1135006070465789992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 1130534361642156102) (lf 57730333745223) (lf 57730333745223)) (node (lf 9298226494919463764140) (lf 17181474884) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 11544059948))))) (node (node (node (node (node (lf 90117) (lf 12885426211) (lf 90117) (lf 90117)) (node (lf 2751782921) (lf 1080963973643681832) (lf 2751782921) (lf 2751782921)) (node (lf 57729259970569) (lf 14496784472) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211023) (lf 130855172161606) (lf 7584211023) (lf 7584211023))) (node (node (lf 79791760605864921497911300) (lf 783705503087001616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583670313) (lf 100061330128950) (lf 7583670313) (lf 7583670313)) (node (lf 103367511432038939215052822) (lf 90169349013516) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 65428660084791)) (node (node (lf 9731948684) (lf 11543363628) (lf 9731948684) (lf 9731948684)) (node (lf 9076653869361651925158) (lf 828747553117241358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321375) (lf 7969741119849947774998) (lf 15101321375) (lf 15101321375)) (lf 3195149)) (node (node (lf 1269907) (lf 16107044950) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 1130512369127571492) (lf 4228309039) (lf 4228309039)) (node (lf 16040927463) (lf 1153012775078117412) (lf 16040927463) (lf 16040927463)) (lf 3440987))) (node (node (node (lf 1597587) (lf 16107724912) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 123151745466408) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 1130537661385048152) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 129757942218856) (lf 1974385) (lf 1974385))) (node (node (lf 9887797105876965343236) (lf 7822230214356251344912) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282405043) (lf 9298167936022699835476) (lf 12282405043) (lf 12282405043)) (node (lf 15034163412) (lf 7969741115451901263886) (lf 15034163412) (lf 15034163412)) (lf 7047159865)) (node (node (lf 117110136283269) (lf 100067638165556) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543145) (lf 1130504671472320532) (lf 4362543145) (lf 4362543145)) (node (lf 843877) (lf 9076843001849941131286) (lf 843877) (lf 843877)) (lf 3326245)) (node (node (lf 4362346527) (lf 6420241643651337650206) (lf 4362346527) (lf 4362346527)) (node (lf 141300197744825) (lf 891803996086911014) (lf 141300197744825) (lf 141300197744825)) (node (lf 131957033582820) (lf 1153056755543883812) (lf 131957033582820) (lf 131957033582820)) (lf 3178857))) (node (node (node (lf 10000375941) (lf 107215269249088) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674252) (lf 1080958476085739564) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839167571) (lf 738665108095631368) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 9076843038133824847960) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 94568603549726) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 10402988040) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056415) (lf 828743699054985236) (lf 2056415) (lf 2056415)) (lf 9445872513900345000124)) (node (node (lf 100615985488007) (lf 123157516910646) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 1044920335768289302) (lf 1548459) (lf 1548459)) (node (lf 1990851) (lf 972878680487821344) (lf 1990851) (lf 1990851)) (lf 3359035)) (node (node (lf 1466531) (lf 8265006123018195828766) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 1130531062167699512) (lf 46734412161093) (lf 46734412161093)) (node (lf 68727060930605) (lf 1153029269094957112) (lf 68727060930605) (lf 68727060930605)) (lf 3424633))) (node (node (node (lf 4765048839) (lf 100065222246416) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260774) (lf 1008901980485697582) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307415701) (lf 9076626821371245559816) (lf 119311307415701) (lf 119311307415701)) (lf 134706483601589)) (node (node (lf 711647915559436422) (lf 12214255656) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424633159703) (lf 828747552983023628) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305037) (lf 17181081620) (lf 15101305037) (lf 15101305037)) (lf 3162371)) (node (node (lf 2214764553) (lf 16912449608) (lf 2214764553) (lf 2214764553)) (node (lf 4362575917) (lf 2056224) (lf 4362575917) (lf 4362575917)) (node (lf 16443613413) (lf 15972810784) (lf 16443613413) (lf 16443613413)) (lf 3457353)) (node (node (lf 88858040197222780681601030) (lf 864786790262095912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 1130537660042870852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091597) (lf 9076843020541638803512) (lf 139104396091597) (lf 139104396091597)) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1597512) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 5235081256) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 15838961772) (lf 1663051) (lf 1663051)) (node (lf 61030076637231) (lf 8560262136579375169606) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 9195012228) (lf 6420241635954756255760) (lf 9195012228) (lf 9195012228)) (node (lf 4362412049) (lf 8855446061760190873654) (lf 4362412049) (lf 4362412049)) (node (lf 5973401685) (lf 129751768203276) (lf 5973401685) (lf 5973401685)) (lf 16577872054)) (node (node (lf 1543675923) (lf 131952938975276) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 10403037198) (lf 3825655861) (lf 3825655861)) (node (lf 12986944728738600517664) (lf 8781478923887937257494) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244303)) (node (node (lf 86441664234464075638292494) (lf 138554572243056) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516143) (lf 1130522264732368932) (lf 516143) (lf 516143)) (node (lf 16577847527) (lf 108862657576996) (lf 16577847527) (lf 16577847527)) (lf 3408225))) (node (node (node (lf 1409359877) (lf 1080971123556745246) (lf 1409359877) (lf 1409359877)) (node (lf 7315234853) (lf 7084333445201925619756) (lf 7315234853) (lf 7315234853)) (node (lf 990904631520952460) (lf 1130534364192292972) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584194665) (lf 17181769832) (lf 7584194665) (lf 7584194665))) (node (node (lf 112709673787531) (lf 864770298527350800) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308953267) (lf 698139315229851656) (lf 16308953267) (lf 16308953267)) (node (lf 778333) (lf 118756785979406) (lf 778333) (lf 778333)) (lf 2072827)) (node (node (lf 954862087049461892) (lf 12080234548) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532897460) (lf 16845537300) (lf 105565532897460) (lf 105565532897460)) (node (lf 1892581) (lf 747687700647411744) (lf 1892581) (lf 1892581)) (lf 3309863)) (node (node (lf 53330676293663) (lf 7084333437505344225310) (lf 53330676293663) (lf 53330676293663)) (node (lf 1153027620231151800) (lf 1044926383417786406) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16108036324) (lf 108862791794726) (lf 16108036324) (lf 16108036324)) (lf 3178861))) (node (node (node (lf 13221666949) (lf 1080976073842098252) (lf 13221666949) (lf 13221666949)) (node (lf 3154436111) (lf 8264952088618760306734) (lf 3154436111) (lf 3154436111)) (node (lf 46734814781461) (lf 891787497707929608) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 9076897090125446414440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 43433863667727) (lf 105563719991326) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025317) (lf 1071941932593037320) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728667) (lf 90169885884436) (lf 1728667) (lf 1728667)) (lf 210014640521278)) (node (node (lf 100065692762246) (lf 112163071557696) (lf 100065692762246) (lf 100065692762246)) (node (lf 1564843) (lf 1098963531296833558) (lf 1564843) (lf 1564843)) (node (lf 7047258181) (lf 891820483057057824) (lf 7047258181) (lf 7047258181)) (lf 3408193)) (node (node (lf 88255274414891845003001860) (lf 1008893184392675358) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943859833552900) (lf 1098979474550980664) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 110016382146554406048989228) (lf 118759604551736) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 9664315408) (lf 13355786375) (lf 13355786375)) (node (lf 3154485289) (lf 1135002771931185198) (lf 3154485289) (lf 3154485289)) (node (lf 8117540287063797563540) (lf 118756383326216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 134705544077493)) (node (node (lf 783713206178758790) (lf 639016) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407757334) (lf 16845471756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353229) (lf 828744798566613014) (lf 16980353229) (lf 16980353229)) (lf 3293443)) (node (node (lf 5972860937) (lf 123158993305676) (lf 5972860937) (lf 5972860937)) (node (lf 8389107757) (lf 127553751547936) (lf 8389107757) (lf 8389107757)) (node (lf 16443547813) (lf 1062968266563715104) (lf 16443547813) (lf 16443547813)) (lf 3408207)) (node (node (lf 100617059360903) (lf 1008901980485435432) (lf 100617059360903) (lf 100617059360903)) (node (lf 13356253318) (lf 13288824902) (lf 13356253318) (lf 13356253318)) (node (lf 139104127590573) (lf 108864805060676) (lf 139104127590573) (lf 139104127590573)) (lf 878288798419763216)))) (node (node (node (node (lf 1335429) (lf 1597518) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 954875276826345512) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053954476615417994) (lf 16375832692) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507192090799) (lf 8707908146763358076998) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 80396297311661228071944203) (lf 8855211853688846254096) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11215908652483279650832) (lf 1008911876090347584) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 6510288983) (lf 1153056753933271052) (lf 6510288983) (lf 6510288983)) (lf 7986913369)) (node (node (lf 12013723795) (lf 105564793733166) (lf 12013723795) (lf 12013723795)) (node (lf 3825655849) (lf 1130534357884059662) (lf 3825655849) (lf 3825655849)) (node (lf 1585320401323098144) (lf 8560181045397803286550) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3408159)) (node (node (lf 105014031999119) (lf 819741997224230942) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575583) (lf 1071946881670430756) (lf 12953575583) (lf 12953575583)) (node (lf 16577781927) (lf 130852890460196) (lf 16577781927) (lf 16577781927)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 107213927022636) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 7084369473998944649260) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097415308) (lf 666607513789169672) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 141303419347177) (lf 17181802604) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 112711552868493) (lf 9298077826646756917264) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864357) (lf 738675560167014408) (lf 64325255864357) (lf 64325255864357)) (node (lf 12765570287955020955674) (lf 8560262105793049591822) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 1711436585663037500)) (node (node (lf 2080563219) (lf 131953475846196) (lf 2080563219) (lf 2080563219)) (node (lf 516157) (lf 137998775877654) (lf 516157) (lf 516157)) (node (lf 1876131) (lf 828753594659684384) (lf 1876131) (lf 1876131)) (lf 3178801)) (node (node (lf 53330676293649) (lf 8855220868584682405918) (lf 53330676293649) (lf 53330676293649)) (node (lf 565315) (lf 140748629696550) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 130853024677926) (lf 7315742763) (lf 7315742763)) (lf 3342701))) (node (node (node (lf 1006706695) (lf 1135023667417153620) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943849737030778894) (lf 864786790799114286) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974708232082422267924) (lf 1071931485487104008) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8389566565)) (node (node (lf 87420906365067) (lf 116558836432926) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759972) (lf 140754333794312) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 9002839851673342902292) (lf 1810525) (lf 1810525)) (lf 141304224686273)) (node (node (lf 3825393685) (lf 123158187999296) (lf 3825393685) (lf 3825393685)) (node (lf 1466523) (lf 137999715434528) (lf 1466523) (lf 1466523)) (node (lf 7315693605) (lf 13288128544) (lf 7315693605) (lf 7315693605)) (lf 3195205)) (node (node (lf 125906229436549) (lf 819749693805658152) (lf 125906229436549) (lf 125906229436549)) (node (lf 954875284410613892) (lf 891820488761327684) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507057873101) (lf 134152767569976) (lf 132507057873101) (lf 132507057873101)) (lf 3441021))) (node (node (node (lf 11208417415) (lf 131951059927056) (lf 11208417415) (lf 11208417415)) (node (lf 4362461225) (lf 8265006135112823734324) (lf 4362461225) (lf 4362461225)) (node (lf 9003002018649834291348) (lf 134149546344456) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1103514964915290292)) (node (node (lf 1140973577) (lf 16107044904) (lf 1140973577) (lf 1140973577)) (node (lf 135802505339063) (lf 1130533258238197772) (lf 135802505339063) (lf 135802505339063)) (node (lf 794719) (lf 972859988789952534) (lf 794719) (lf 794719)) (lf 3482023)) (node (node (lf 5973155873) (lf 704590) (lf 5973155873) (lf 5973155873)) (node (lf 12685058221) (lf 17181925408) (lf 12685058221) (lf 12685058221)) (node (lf 7986815079) (lf 1071984262045827104) (lf 7986815079) (lf 7986815079)) (lf 3424597)) (node (node (lf 1035927981531652258) (lf 98960878764072) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166964805) (lf 1062958374113345606) (lf 48933166964805) (lf 48933166964805)) (node (lf 9298240007368016167084) (lf 130855037943876) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 13087522846)))) (node (node (node (node (lf 1335431) (lf 15033172035) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 131948912164904) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 2097307) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080995317913796782) (lf 129756868477016) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7453250302387237781643) (lf 8264925050528321617936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124835160998084624) (lf 131948912230478) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 729173) (lf 972855590743441422) (lf 729173) (lf 729173)) (lf 7986683961)) (node (node (lf 3556941843) (lf 11677646894) (lf 3556941843) (lf 3556941843)) (node (lf 3825639465) (lf 738675560972320788) (lf 3825639465) (lf 3825639465)) (node (lf 1153045214564942040) (lf 130851950936086) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178789)) (node (node (lf 999903581552459926) (lf 86867190284318) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864796144030826654) (lf 140748495478820) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7584161865) (lf 8560262117887677497380) (lf 7584161865) (lf 7584161865)) (lf 3228003))) (node (node (node (lf 9463472261) (lf 1135014320024813612) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 8855301941074556616748) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879339946054) (lf 9002677715489687502856) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 140753663541484) (lf 17181868148) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7527046280383705464964) (lf 9298113855443775946768) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337364) (lf 1130504670667014152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056413) (lf 1153056754067488782) (lf 2056413) (lf 2056413)) (lf 141304224653533)) (node (node (lf 5838921751) (lf 112162400469046) (lf 5838921751) (lf 5838921751)) (node (lf 516123) (lf 882790749182656534) (lf 516123) (lf 516123)) (node (lf 1892515) (lf 1071947978161569824) (lf 1892515) (lf 1892515)) (lf 3277107)) (node (node (lf 417827) (lf 8855256897381701435422) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 1130512370469748792) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 1153049059096592422) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3482023))) (node (node (node (lf 2617368583) (lf 9664004112) (lf 2617368583) (lf 2617368583)) (node (lf 105015105872015) (lf 8265006131814288850990) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311307530389) (lf 9002758780282980319240) (lf 119311307530389) (lf 119311307530389)) (lf 7852433461)) (node (node (lf 96217938927759) (lf 138549069316126) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424645268) (lf 85221546655756) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241820749) (lf 127553281785876) (lf 6241820749) (lf 6241820749)) (lf 141304157569216)) (node (node (lf 5972959255) (lf 639048) (lf 5972959255) (lf 5972959255)) (node (lf 2056347) (lf 107762541953056) (lf 2056347) (lf 2056347)) (node (lf 15906709733) (lf 140750776483872) (lf 15906709733) (lf 15906709733)) (lf 3211591)) (node (node (lf 1026919682161262724) (lf 94563234840616) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 1044942876092203076) (lf 1630279) (lf 1630279)) (node (lf 130307900154029) (lf 8781623057767711047736) (lf 130307900154029) (lf 130307900154029)) (lf 3408255))) (node (node (node (lf 1122313) (lf 7084261372214724771856) (lf 1122313) (lf 1122313)) (node (lf 7583834159) (lf 864791189785149494) (lf 7583834159) (lf 7583834159)) (node (lf 65426781003847) (lf 78074720927756) (lf 65426781003847) (lf 65426781003847)) (lf 7986896983)) (node (node (lf 2214731785) (lf 100067101294636) (lf 2214731785) (lf 2214731785)) (node (lf 135801968418983) (lf 698140415144149006) (lf 135801968418983) (lf 135801968418983)) (node (lf 6376054815) (lf 1107967979624333334) (lf 6376054815) (lf 6376054815)) (lf 3227913)) (node (node (lf 10330573028833030733832) (lf 14227783764) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 4362592311) (lf 1130504672546062372) (lf 4362592311) (lf 4362592311)) (node (lf 7449927751) (lf 91270471270436) (lf 7449927751) (lf 7449927751)) (lf 3473751)) (node (node (lf 2751782949) (lf 864791188308672552) (lf 2751782949) (lf 2751782949)) (node (lf 48933166964745) (lf 1098987171132375110) (lf 48933166964745) (lf 48933166964745)) (node (lf 9298240007367613317292) (lf 1153051260133146692) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 13087637548))))) (node (node (node (node (node (lf 286725) (lf 12885450816) (lf 286725) (lf 286725)) (node (lf 7046766631) (lf 105557948629032) (lf 7046766631) (lf 7046766631)) (node (lf 57730333745161) (lf 16846094424) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584210991) (lf 134153707094086) (lf 7584210991) (lf 7584210991))) (node (node (lf 79174032212100) (lf 819734300642836496) (lf 79174032212100) (lf 79174032212100)) (node (lf 4362444817) (lf 1008906378532208694) (lf 4362444817) (lf 4362444817)) (node (lf 103367511432038389123694614) (lf 7969732107153134878732) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 7986667575)) (node (node (lf 9731948680) (lf 116559775957036) (lf 9731948680) (lf 9731948680)) (node (lf 9076653869361651925142) (lf 882790748645785614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 7305739397988488773654) (lf 1843297) (lf 1843297)) (lf 3244301)) (node (node (lf 1269899) (lf 16912449622) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 11006148635) (lf 4228309023) (lf 4228309023)) (node (lf 16577798375) (lf 101166076067876) (lf 16577798375) (lf 16577798375)) (lf 3473755))) (node (node (node (lf 7158066364012550996100) (lf 16912449603) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 131948912230440) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 1130538760896692312) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 130857453863016) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797121270128132100) (lf 8264952072126085890064) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12148170899) (lf 1080987063388209238) (lf 12148170899) (lf 12148170899)) (node (lf 1777876) (lf 101164599672846) (lf 1777876) (lf 1777876)) (lf 1693418338862694456)) (node (node (lf 98966046916740) (lf 105565196386356) (lf 98966046916740) (lf 98966046916740)) (node (lf 532537) (lf 882790749048438804) (lf 532537) (lf 532537)) (node (lf 876645) (lf 1153049058022850582) (lf 876645) (lf 876645)) (lf 3162407)) (node (node (lf 6509830175) (lf 6715389548831227346974) (lf 6509830175) (lf 6509830175)) (node (lf 141300197728441) (lf 1130512369261789222) (lf 141300197728441) (lf 141300197728441)) (node (lf 131957033582820) (lf 101166210285606) (lf 131957033582820) (lf 131957033582820)) (lf 3211625))) (node (node (node (lf 11074117765) (lf 112163272884296) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 1135001672419491884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309199059) (lf 747672307484590088) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 9076870059731589120088) (lf 16577896691) (lf 16577896691))) (node (node (lf 25840603766799) (lf 95668115193886) (lf 25840603766799) (lf 25840603766799)) (node (lf 103916265447589) (lf 16845438984) (lf 103916265447589) (lf 103916265447589)) (node (lf 1826971) (lf 972858889278324756) (lf 1826971) (lf 1826971)) (lf 9445872513899808129212)) (node (node (lf 819742003734659206) (lf 131953610063926) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548443) (lf 1130533258909286422) (lf 1548443) (lf 1548443)) (node (lf 8929278100447367282850) (lf 1044936275599491104) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391803)) (node (node (lf 1351717) (lf 9298023791147809767454) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 1130533261190987832) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129722466349) (lf 108863999754296) (lf 62129722466349) (lf 62129722466349)) (lf 3449251))) (node (node (node (lf 9597689991) (lf 105562780467216) (lf 9597689991) (lf 9597689991)) (node (lf 1071952929991475342) (lf 8265096203806836424750) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704738771093) (lf 107761266884616) (lf 134704738771093) (lf 134704738771093)) (lf 139104664461525)) (node (node (lf 783705509597364358) (lf 12885426216) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93696104730989123407855654) (lf 882790748511567884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980386013) (lf 9003056024455457079316) (lf 16980386013) (lf 16980386013)) (lf 3187075)) (node (node (lf 3825475605) (lf 13690847308) (lf 3825475605) (lf 3825475605)) (node (lf 8389140541) (lf 118753161642011) (lf 8389140541) (lf 8389140541)) (node (lf 15906676933) (lf 16509747232) (lf 15906676933) (lf 15906676933)) (lf 3457357)) (node (node (lf 88859811084653856798556166) (lf 95662343831592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1130538759554515012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091565) (lf 1153052358839484472) (lf 139104396091565) (lf 139104396091565)) (lf 116561319460899)))) (node (node (node (node (lf 1106053) (lf 13690830915) (lf 1106053) (lf 1106053)) (node (lf 3825541157) (lf 116553870278696) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 16846258284) (lf 5302231115) (lf 5302231115)) (node (lf 7449927759) (lf 8781623065464292442182) (lf 7449927759) (lf 7449927759))) (node (node (lf 9664798854) (lf 7084324422609508073488) (lf 9664798854) (lf 9664798854)) (node (lf 7583834153) (lf 9298167919530025418806) (lf 7583834153) (lf 7583834153)) (node (lf 5973401685) (lf 135249326424076) (lf 5973401685) (lf 5973401685)) (lf 135805928259766)) (node (node (lf 10134659219) (lf 138550008840236) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 16845488142) (lf 3825655861) (lf 3825655861)) (node (lf 12986944728738600517664) (lf 9076626829067826954262) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326223)) (node (node (lf 86441664369572614550798358) (lf 774706000279437342) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516127) (lf 1044925283906158628) (lf 516127) (lf 516127)) (node (lf 16040911047) (lf 118758262374436) (lf 16040911047) (lf 16040911047)) (lf 3440993))) (node (node (node (lf 2483101701) (lf 107214061027368) (lf 2483101701) (lf 2483101701)) (node (lf 7315234829) (lf 7527055302971760164908) (lf 7315234829) (lf 7315234829)) (node (lf 1062962225558880396) (lf 140753461534830) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192107241) (lf 130857722298476) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112711552835723) (lf 7822284257551779889168) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929043885775664726162) (lf 698140414741495816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761939) (lf 127552879132686) (lf 761939) (lf 761939)) (lf 2056435)) (node (node (lf 954862087049461892) (lf 116560312827956) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416630964) (lf 1044920335634071572) (lf 12416630964) (lf 12416630964)) (node (lf 1925349) (lf 11006148640) (lf 1925349) (lf 1925349)) (lf 3326247)) (node (node (lf 4362346513) (lf 783713201815928862) (lf 4362346513) (lf 4362346513)) (node (lf 140750441922748) (lf 1130531060959739942) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925227) (lf 8560181054193896308774) (lf 1925227) (lf 1925227)) (lf 3195245))) (node (node (node (lf 13221798021) (lf 1135019269370642508) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 819750794927980590) (lf 7449468967) (lf 7449468967)) (node (lf 51132995510293) (lf 9127067656) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 1153056760509939822) (lf 2007157) (lf 2007157))) (node (node (lf 81604190059559036492267526) (lf 10603790366) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702591025301) (lf 1130537656016338952) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056395) (lf 8781397857995132813332) (lf 2056395) (lf 2056395)) (lf 210014103650366)) (node (node (lf 100066162565254) (lf 12885540928) (lf 100066162565254) (lf 100066162565254)) (node (lf 1564827) (lf 1107970730551590934) (lf 1564827) (lf 1564827)) (node (lf 7047258149) (lf 13153894432) (lf 7047258149) (lf 7047258149)) (lf 3506497)) (node (node (lf 88255274414894044026257412) (lf 1080950779504345118) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377247941) (lf 1130537659237564472) (lf 125908377247941) (lf 125908377247941)) (node (lf 110016824881924623630434348) (lf 127555697705016) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3375485))) (node (node (node (lf 10134610055) (lf 116557896908816) (lf 10134610055) (lf 10134610055)) (node (lf 4362461229) (lf 8855446057362144362542) (lf 4362461229) (lf 4362461229)) (node (lf 9003002018649834406036) (lf 127552476479496) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1135041812513980628)) (node (node (lf 1187857) (lf 14227767336) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 972862741059141644) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 882787994900365334) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 5973155861) (lf 131955086458956) (lf 5973155861) (lf 5973155861)) (node (lf 12953559221) (lf 138004279394336) (lf 12953559221) (lf 12953559221)) (node (lf 15369543845) (lf 1071975465952673824) (lf 15369543845) (lf 15369543845)) (lf 3457359)) (node (node (lf 127005875364007) (lf 1080959575597105192) (lf 127005875364007) (lf 127005875364007)) (node (lf 126457193447558) (lf 16845946950) (lf 126457193447558) (lf 126457193447558)) (node (lf 130307497500845) (lf 118760409858116) (lf 130307497500845) (lf 130307497500845)) (lf 107212048089104)))) (node (node (node (node (lf 1597573) (lf 14228676692) (lf 1597573) (lf 1597573)) (node (lf 3825541129) (lf 1008918473160097832) (lf 3825541129) (lf 3825541129)) (node (lf 1679437) (lf 16846323828) (lf 1679437) (lf 1679437)) (node (lf 132507192058031) (lf 9076843028238220197958) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9597722763) (lf 9297933711458680799248) (lf 9597722763) (lf 9597722763)) (node (lf 11216124825265393434640) (lf 1080969471202017344) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 5973401673) (lf 82472901722126) (lf 5973401673) (lf 5973401673)) (lf 7986913337)) (node (node (lf 14161207443) (lf 11677532206) (lf 14161207443) (lf 14161207443)) (node (lf 466999) (lf 698140415546802196) (lf 466999) (lf 466999)) (node (lf 141302345490649) (lf 118757322850326) (lf 141302345490649) (lf 141302345490649)) (lf 3440927)) (node (node (lf 122606218043535) (lf 864777994169024542) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292335) (lf 1130534359360454692) (lf 12819292335) (lf 12819292335)) (node (lf 15503777959) (lf 134151425392676) (lf 15503777959) (lf 15503777959)) (lf 3539297))) (node (node (node (lf 4630618117) (lf 918841537910636588) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 819749695953223724) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197556295) (lf 6789068426640514777096) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153054011731837160) (lf 135255903092846) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 112711552835717) (lf 1008885487811280912) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864341) (lf 1130493675550572552) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827037) (lf 8781623034677966864398) (lf 1827037) (lf 1827037)) (lf 1711436585662906428)) (node (node (lf 2080563207) (lf 138550545711156) (lf 2080563207) (lf 2080563207)) (node (lf 499763) (lf 738675561106538518) (lf 499763) (lf 499763)) (node (lf 1925351) (lf 11140382752) (lf 1925351) (lf 1925351)) (lf 3211569)) (node (node (lf 303139) (lf 7084369466302363254814) (lf 303139) (lf 303139)) (node (lf 581699) (lf 882806692436803640) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 8560262118987189125158) (lf 16040960235) (lf 16040960235)) (lf 3244399))) (node (node (node (lf 1543577607) (lf 131954482479190) (lf 1543577607) (lf 1543577607)) (node (lf 96218744414351) (lf 864786791201767470) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726248130400518164) (lf 90169080578056) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8389566549)) (node (node (lf 96216999387275) (lf 10603905054) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424759956) (lf 698136016963354636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321749) (lf 107762072190996) (lf 6510321749) (lf 6510321749)) (lf 141304224555201)) (node (node (lf 5972877333) (lf 131954281152576) (lf 5972877333) (lf 5972877333)) (node (lf 2056371) (lf 91269867290656) (lf 2056371) (lf 2056371)) (node (lf 7852564549) (lf 972886377069330464) (lf 7852564549) (lf 7852564549)) (lf 3293509)) (node (node (lf 810742502000967812) (lf 864785690750451752) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1026932878448541828) (lf 13154607172) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507057873069) (lf 135252279214136) (lf 132507057873069) (lf 132507057873069)) (lf 3506557))) (node (node (node (lf 13355901063) (lf 138548129792016) (lf 13355901063) (lf 13355901063)) (node (lf 3154452497) (lf 1008905279020580916) (lf 3154452497) (lf 3154452497)) (node (lf 65426915254343) (lf 135249057988616) (lf 65426915254343) (lf 65426915254343)) (lf 1135041811574325428)) (node (node (lf 2214731791) (lf 16912449576) (lf 2214731791) (lf 2214731791)) (node (lf 101717107859607) (lf 1071941932861472780) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338079) (lf 1044917583901622294) (lf 6510338079) (lf 6510338079)) (lf 3547567)) (node (node (lf 5973155849) (lf 15033172046) (lf 5973155849) (lf 5973155849)) (node (lf 16980091061) (lf 747687708499165220) (lf 16980091061) (lf 16980091061)) (node (lf 7047274567) (lf 1099005860212703264) (lf 7047274567) (lf 7047274567)) (lf 3359063)) (node (node (lf 1035923583015338118) (lf 954862082686615592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 1130533262130511942) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855504637150434525356) (lf 134153572876356) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1335336)))) (node (node (node (node (lf 1597575) (lf 15033983072) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 138546787237928) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 2097403) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436268718) (lf 130856380121176) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1155085) (lf 8855220860888101011472) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 138546787303502) (lf 1466419) (lf 1466419)) (node (lf 6510288969) (lf 1071934784021987342) (lf 6510288969) (lf 6510288969)) (lf 7852597337)) (node (node (lf 3556941829) (lf 123156980039726) (lf 3556941829) (lf 3556941829)) (node (lf 3825639465) (lf 1130493676355878932) (lf 3825639465) (lf 3825639465)) (node (lf 140752589668572) (lf 135249997512726) (lf 140752589668572) (lf 140752589668572)) (lf 3195173)) (node (node (lf 999903581552459918) (lf 1008893184392364062) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 828753601303609382) (lf 1581121) (lf 1581121)) (node (lf 7584161833) (lf 8707836070477622345764) (lf 7584161833) (lf 7584161833)) (lf 3260771))) (node (node (node (lf 10000343173) (lf 107214061289518) (lf 10000343173) (lf 10000343173)) (node (lf 846771849111306380) (lf 1080958476085690412) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322848423038629232654) (lf 6789077433839769534472) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 140753663541480) (lf 17181884534) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 918828891648401546) (lf 9298167898639304491024) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93091568025198314593222676) (lf 882790748243132424) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810587) (lf 675621310113693716) (lf 1810587) (lf 1810587)) (lf 141304224653501)) (node (node (lf 30238650327059) (lf 12214452278) (lf 30238650327059) (lf 30238650327059)) (node (lf 11584834534455200006170) (lf 891797948437413910) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1990891) (lf 882806686598234144) (lf 1990891) (lf 1990891)) (lf 3391797)) (node (node (lf 1351843) (lf 9297978755151535980574) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 12349300792) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 9076870032243798425638) (lf 1941613) (lf 1941613)) (lf 3252619))) (node (node (node (lf 4764852231) (lf 94567664025616) (lf 4764852231) (lf 4764852231)) (node (lf 131404458746023) (lf 8855301942174068244526) (lf 131404458746023) (lf 131404458746023)) (node (lf 134705007239381) (lf 101164197019656) (lf 134705007239381) (lf 134705007239381)) (lf 68727329169461)) (node (node (lf 96217938911371) (lf 11543085096) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 738675560435449868) (lf 1499191) (lf 1499191)) (node (lf 8389369941) (lf 129752305074196) (lf 8389369941) (lf 8389369941)) (lf 141304157438144)) (node (node (lf 3825393673) (lf 704584) (lf 3825393673) (lf 3825393673)) (node (lf 9224227824150015983770) (lf 108862053597216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443580645) (lf 14496235552) (lf 16443580645) (lf 16443580645)) (lf 3227975)) (node (node (lf 8412526040113556504708) (lf 94563771711528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 1062957274601717828) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104396091621) (lf 9002983986652628320312) (lf 139104396091621) (lf 139104396091621)) (lf 3441023))) (node (node (node (lf 2751602697) (lf 8264852992934283558928) (lf 2751602697) (lf 2751602697)) (node (lf 7583686673) (lf 8265006136212335362102) (lf 7583686673) (lf 7583686673)) (node (lf 65426780905495) (lf 9395503116) (lf 65426780905495) (lf 65426780905495)) (lf 974935)) (node (node (lf 79724190736521) (lf 105564659515436) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802505322663) (lf 85221680873486) (lf 135802505322663) (lf 135802505322663)) (node (lf 778319) (lf 90170020102166) (lf 778319) (lf 778319)) (lf 3293449)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 882795697320525860) (lf 4362592303) (lf 4362592303)) (node (lf 7449927719) (lf 7969741127546529169444) (lf 7449927719) (lf 7449927719)) (lf 3490135)) (node (node (lf 22542605918217) (lf 100060390408232) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 1130538759688732742) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 118760544075846) (lf 1957999) (lf 1957999)) (lf 13087653934))))) (node (node (node (node (node (lf 548869) (lf 13087801408) (lf 548869) (lf 548869)) (node (lf 31338833174537) (lf 1008911876090232872) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101460469257547055112) (lf 15570526312) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 62129856700463) (lf 135253218738246) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 79174032212100) (lf 864770297587630096) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583834157) (lf 1008906378532274230) (lf 7583834157) (lf 7583834157)) (node (lf 1777753) (lf 107761535320076) (lf 1777753) (lf 1777753)) (lf 16577872102)) (node (node (lf 9731932296) (lf 11543429164) (lf 9731932296) (lf 9731932296)) (node (lf 9076653868811560468630) (lf 891797947900542990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555800609) (lf 101165136543766) (lf 53332555800609) (lf 53332555800609)) (lf 3162383)) (node (node (lf 1302559) (lf 131956428636256) (lf 1302559) (lf 1302559)) (node (lf 516151) (lf 11007123492) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 9002839860469435924516) (lf 15638257863) (lf 15638257863)) (lf 3318163))) (node (node (node (lf 1089541) (lf 16913031292) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 1080987063388209192) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 1130533264412213352) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211053) (lf 134155988795496) (lf 7584211053) (lf 7584211053))) (node (node (lf 9887797121270329483268) (lf 9297969740255699828752) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16308936883) (lf 698134917183275016) (lf 16308936883) (lf 16308936883)) (node (lf 1835225) (lf 108861181181966) (lf 1835225) (lf 1835225)) (lf 1693418338057388088)) (node (node (lf 116558232961156) (lf 12080185396) (lf 116558232961156) (lf 116558232961156)) (node (lf 466985) (lf 891797948303196180) (lf 466985) (lf 466985)) (node (lf 843843) (lf 1153051257046138902) (lf 843843) (lf 843843)) (lf 3211559)) (node (node (lf 35736342749201) (lf 7084324430306089467934) (lf 35736342749201) (lf 35736342749201)) (node (lf 106115624304824) (lf 11141341222) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638249700) (lf 107763280150566) (lf 15638249700) (lf 15638249700)) (lf 3309929))) (node (node (node (lf 13221601413) (lf 131954482479176) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763625100) (lf 1080958476085805100) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916691) (lf 828737101985218568) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 9076897081329353392216) (lf 16443662547) (lf 16443662547))) (node (node (lf 43432789811215) (lf 98966650126366) (lf 43432789811215) (lf 43432789811215)) (node (lf 103916265447573) (lf 1044920334828765192) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728715) (lf 1098959680723746836) (lf 1728715) (lf 1728715)) (lf 9335178535360133824700)) (node (node (lf 86871553228934) (lf 138550679928886) (lf 86871553228934) (lf 86871553228934)) (node (lf 2056381) (lf 1071941933532561430) (lf 2056381) (lf 2056381)) (node (lf 1876069) (lf 1098979471933243424) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 29140078370853) (lf 86867190546462) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 1071957876786708536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792233005) (lf 7969885253729721565240) (lf 68726792233005) (lf 68726792233005)) (lf 3506553))) (node (node (node (lf 10134560903) (lf 9664266256) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 1008901980485763118) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470204565) (lf 108860778528776) (lf 134704470204565) (lf 134704470204565)) (lf 139104664461493)) (node (node (lf 783713206245908618) (lf 589864) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93696104730989123407855638) (lf 891797947766325260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832804045) (lf 1153055654958497812) (lf 14832804045) (lf 14832804045)) (lf 3195139)) (node (node (lf 5972959253) (lf 116561923440716) (lf 5972959253) (lf 5972959253)) (node (lf 4094074925) (lf 118757658394656) (lf 4094074925) (lf 4094074925)) (node (lf 15906676901) (lf 2097184) (lf 15906676901) (lf 15906676901)) (lf 3490125)) (node (node (lf 88859811120682653817520134) (lf 95662746484776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 140754334285892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057627309) (lf 9076897063737167347768) (lf 132507057627309) (lf 132507057627309)) (lf 10939924496)))) (node (node (node (node (lf 1138821) (lf 13691805772) (lf 1138821) (lf 1138821)) (node (lf 2751766537) (lf 5771952168) (lf 2751766537) (lf 2751766537)) (node (lf 15772262603) (lf 15973179502) (lf 15772262603) (lf 15772262603)) (node (lf 7449731119) (lf 9076770970644182138950) (lf 7449731119) (lf 7449731119))) (node (node (lf 9664798852) (lf 7527046280379342618640) (lf 9664798852) (lf 9664798852)) (node (lf 7583637521) (lf 954868679756595264) (lf 7583637521) (lf 7583637521)) (node (lf 53332287348809) (lf 8707836057283482812428) (lf 53332287348809) (lf 53332287348809)) (lf 16577773750)) (node (node (lf 12013707411) (lf 98967723868206) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 1062934733740933134) (lf 4362543159) (lf 4362543159)) (node (lf 1585320401457348640) (lf 107762206408726) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3424537)) (node (node (lf 86441664369572614550798350) (lf 783713199668396062) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953575607) (lf 1062939682415673380) (lf 12953575607) (lf 12953575607)) (node (lf 16040911015) (lf 127554355527716) (lf 16040911015) (lf 16040911015)) (lf 3473761))) (node (node (node (lf 4630585349) (lf 107214463729704) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 783720898934194220) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464460) (lf 1130538762775740532) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303419363565) (lf 134156257230956) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 95117487743109) (lf 8265006115321614434320) (lf 95117487743109) (lf 95117487743109)) (node (lf 1482805) (lf 85221278220296) (lf 1482805) (lf 1482805)) (node (lf 761931) (lf 129751902421006) (lf 761931) (lf 761931)) (lf 2056427)) (node (node (lf 116560313360516) (lf 12080300084) (lf 116560313360516) (lf 116560313360516)) (node (lf 12886417590) (lf 1130537656821645332) (lf 12886417590) (lf 12886417590)) (node (lf 1990885) (lf 972867685371379744) (lf 1990885) (lf 1990885)) (lf 3391789)) (node (node (lf 6509830161) (lf 783713202352799774) (lf 6509830161) (lf 6509830161)) (node (lf 140750441922744) (lf 1062940781927301158) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449976939) (lf 118758396592166) (lf 7449976939) (lf 7449976939)) (lf 3244397))) (node (node (node (lf 7231862348606289805445) (lf 131954482479182) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468943) (lf 819750795464851502) (lf 7449468943) (lf 7449468943)) (node (lf 64327135043605) (lf 972852292208558088) (lf 64327135043605) (lf 64327135043605)) (lf 8389566579)) (node (node (lf 81605370723237347941498886) (lf 112160789856286) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702322458773) (lf 1130538755527983112) (lf 134702322458773) (lf 134702322458773)) (node (lf 1663131) (lf 101165002326036) (lf 1663131) (lf 1663131)) (lf 1720439936224313406)) (node (node (lf 2214780949) (lf 116561118134336) (lf 2214780949) (lf 2214780949)) (node (lf 2056383) (lf 1130538756467507222) (lf 2056383) (lf 2056383)) (node (lf 7852630117) (lf 1044942872669356064) (lf 7852630117) (lf 7852630117)) (lf 3522881)) (node (node (lf 99517413499013) (lf 783720896249823272) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 1130538758749208632) (lf 117111747289221) (lf 117111747289221)) (node (lf 110016824881924623227781164) (lf 129754720993336) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3391869))) (node (node (node (lf 11208351879) (lf 9664380944) (lf 11208351879) (lf 11208351879)) (node (lf 3154485265) (lf 7084369478396991160372) (lf 3154485265) (lf 3154485265)) (node (lf 9002984002601856041108) (lf 129751499767816) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1135041812513980596)) (node (node (lf 9346855575561) (lf 704552) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957911) (lf 1044920335097200652) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510338135) (lf 891795194289324054) (lf 6510338135) (lf 6510338135)) (lf 3416479)) (node (node (lf 3825475593) (lf 138552156323916) (lf 3825475593) (lf 3825475593)) (node (lf 12953559213) (lf 138005219033120) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 1098997064119549984) (lf 1892455) (lf 1892455)) (lf 3490127)) (node (node (lf 127005338427527) (lf 819754091852234792) (lf 127005338427527) (lf 127005338427527)) (node (lf 126457193447558) (lf 972886381565771846) (lf 126457193447558) (lf 126457193447558)) (node (lf 139104127393965) (lf 127556503011396) (lf 139104127393965) (lf 139104127393965)) (lf 1080971122617221136)))) (node (node (node (node (lf 1138823) (lf 704579) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 5772001320) (lf 7046897705) (lf 7046897705)) (node (lf 59928551661581) (lf 16510050422) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957436268774) (lf 1153056757825585222) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 13624254603) (lf 7084333429808762830864) (lf 13624254603) (lf 13624254603)) (node (lf 11216124835161132335120) (lf 8855446067257749012544) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 729175) (lf 747675606019473422) (lf 729175) (lf 729175)) (lf 7986815065)) (node (node (lf 7748434236364146507923) (lf 11677581358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 85222083526676) (lf 4362543157) (lf 4362543157)) (node (lf 141302345474265) (lf 127553416003606) (lf 141302345474265) (lf 141302345474265)) (lf 3473695)) (node (node (lf 855771350710796430) (lf 86866250760222) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292319) (lf 1130537657895387172) (lf 12819292319) (lf 12819292319)) (node (lf 9076870068535266164902) (lf 135250937036836) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162467))) (node (node (node (lf 4630683653) (lf 107213927071788) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125901) (lf 864785691690139692) (lf 130303739125901) (lf 130303739125901)) (node (lf 61029271330887) (lf 81372987424776) (lf 61029271330887) (lf 61029271330887)) (node (lf 1153054011731837160) (lf 17181818990) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 774698310208405636) (lf 1080943082922950672) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987297813) (lf 747682759421771784) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 1153040261392826382) (lf 1810643) (lf 1810643)) (lf 1711436585126035516)) (node (node (lf 3691241495) (lf 105565330604086) (lf 3691241495) (lf 3691241495)) (node (lf 516147) (lf 1130493676490096662) (lf 516147) (lf 516147)) (node (lf 1990887) (lf 972868784883023904) (lf 1990887) (lf 1990887)) (lf 3244337)) (node (node (lf 319523) (lf 819741998432305182) (lf 319523) (lf 319523)) (node (lf 614467) (lf 1130511270958104632) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 8781623047872106397734) (lf 15906726091) (lf 15906726091)) (lf 3285391))) (node (node (node (lf 2617319431) (lf 1135039060579942512) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971431) (lf 7822284274044454305838) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311307530437) (lf 9002749773083725561864) (lf 119311307530437) (lf 119311307530437)) (lf 8389566517)) (node (node (lf 87420906365063) (lf 123155906297886) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002839869819446395028) (lf 698139315498287116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321741) (lf 7969876226739257507860) (lf 6510321741) (lf 6510321741)) (lf 141303419248833)) (node (node (lf 2214780937) (lf 138551351017536) (lf 2214780937) (lf 2214780937)) (node (lf 1400987) (lf 137999849668640) (lf 1400987) (lf 1400987)) (node (lf 7852564517) (lf 1044943972181000224) (lf 7852564517) (lf 7852564517)) (lf 3342661)) (node (node (lf 1026919682631049378) (lf 94562832187432) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026937276495052932) (lf 16845930564) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104127639757) (lf 17181376568) (lf 139104127639757) (lf 139104127639757)) (lf 3359103))) (node (node (node (lf 13356032135) (lf 711647908646338576) (lf 13356032135) (lf 13356032135)) (node (lf 7583686697) (lf 8265096207105371308084) (lf 7583686697) (lf 7583686697)) (node (lf 48934106488855) (lf 17180983304) (lf 48934106488855) (lf 48934106488855)) (lf 2023543)) (node (node (lf 1140957193) (lf 95669054717996) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 1098963530625744908) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376054863) (lf 1062931982679539734) (lf 6376054863) (lf 6376054863)) (lf 3178761)) (node (node (lf 10330573028833030750228) (lf 16107044942) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 16980091053) (lf 1130494776941264932) (lf 16980091053) (lf 16980091053)) (node (lf 7047274535) (lf 140753058463776) (lf 7047274535) (lf 7047274535)) (lf 3408215)) (node (node (lf 1035927981061849222) (lf 1008905279020367912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 1071965573368102982) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368015970476) (lf 135253084520516) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 1597480)))) (node (node (node (node (lf 1204363) (lf 16107044899) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 1008922871206674472) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871693) (lf 1044953871208480856) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436235950) (lf 135254426697816) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 24740152582155) (lf 9297942718657935556624) (lf 24740152582155) (lf 24740152582155)) (node (lf 3691421747) (lf 1080987063388209230) (lf 3691421747) (lf 3691421747)) (node (lf 794713) (lf 90169483231246) (lf 794713) (lf 794713)) (lf 7852597305)) (node (node (lf 5704687637) (lf 131953073193006) (lf 5704687637) (lf 5704687637)) (node (lf 466997) (lf 747682760227078164) (lf 466997) (lf 466997)) (node (lf 140752589668568) (lf 8560262110191096102934) (lf 140752589668568) (lf 140752589668568)) (lf 3227941)) (node (node (lf 8191210140077751713934) (lf 1080950779504033822) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362543137) (lf 1130504672680280102) (lf 4362543137) (lf 4362543137)) (node (lf 7047028777) (lf 1153049058962374692) (lf 7047028777) (lf 7047028777)) (lf 3309923))) (node (node (node (lf 11074084997) (lf 1080971124630487086) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763674276) (lf 918828887218683948) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879339945998) (lf 82472499068936) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 140753663525096) (lf 8781695132953935151192) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 918828891447050372) (lf 9298239956233342550032) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740197) (lf 891797947497889800) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827027) (lf 6789077440436839301140) (lf 1827027) (lf 1827027)) (lf 9445872513900345131228)) (node (node (lf 47832447049751) (lf 116560447045686) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 10403102742) (lf 1564861) (lf 1564861)) (node (lf 1925315) (lf 891813885987192864) (lf 1925315) (lf 1925315)) (lf 3424567)) (node (node (lf 1368227) (lf 864777995108745246) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 16845832248) (lf 1663171) (lf 1663171)) (node (lf 68726792478765) (lf 1153056755678101542) (lf 68726792478765) (lf 68726792478765)) (lf 3375481))) (node (node (node (lf 2617434119) (lf 95667175669776) (lf 2617434119) (lf 2617434119)) (node (lf 131403384938639) (lf 954858784151945262) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510599237781) (lf 7969822176946659196936) (lf 121510599237781) (lf 121510599237781)) (lf 139104664576213)) (node (node (lf 96217938911367) (lf 11677319208) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772698647) (lf 1130493675819008012) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369933) (lf 134150351650836) (lf 8389369933) (lf 8389369933)) (lf 141303352131776)) (node (node (lf 5972877321) (lf 15033172040) (lf 5972877321) (lf 5972877321)) (node (lf 1548349) (lf 138001997414432) (lf 1548349) (lf 1548349)) (node (lf 15638241477) (lf 15570108448) (lf 15638241477) (lf 15638241477)) (lf 3293511)) (node (node (lf 1368103) (lf 1008900880973791272) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 1071964473856475204) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507057823949) (lf 9076770962947600744504) (lf 132507057823949) (lf 132507057823949)) (lf 3473791))) (node (node (node (lf 4899086345) (lf 8855148803294062952464) (lf 4899086345) (lf 4899086345)) (node (lf 4362444841) (lf 100061330079798) (lf 4362444841) (lf 4362444841)) (node (lf 103367511432038939215151174) (lf 972854491231813644) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 974903)) (node (node (lf 79724123619464) (lf 11543314476) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968320663) (lf 738675560569667598) (lf 135801968320663) (lf 135801968320663)) (node (lf 6375989279) (lf 7969732112650693017622) (lf 6375989279) (lf 6375989279)) (lf 3326217)) (node (node (lf 253979) (lf 138552693194836) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 1130511269615927332) (lf 4362592287) (lf 4362592287)) (node (lf 7986798663) (lf 8781397866791225835556) (lf 7986798663) (lf 7986798663)) (lf 3359067)) (node (node (lf 57727112241189) (lf 100061329932328) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 140750777180230) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584211051) (lf 127556637229126) (lf 7584211051) (lf 7584211051)) (lf 13087703092))))))
set_option maxRecDepth 524288 in
private def p26124 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x332c6c484630776157c1eb4f9782de34b27cacd930c6236627c9c24b03c93e460db858103ce0b743464f8f849203aa7c6cf851b193e2e02180c09f130b747c3c68b1b2d3d6e1cb8f5a82571194166812a9ed71e1c39542db898210a2003c1b703ce0b6c0f282dd1b2e09242c58e910a7a1862002cd310f4500060398d7b00ea362c2c0806d193e000c0008005000e092c7b581e5030e1cb43a3876107ca11d40a482f91b2d3e160b88d2c9f0703ec6964f81849a07927bfc5f30a7a19b27bec0771d6d3dee0ac8d2c9ef315a42308f169cb70eec72d4f7782ae34b216dc2e305b53dd6351869d1b0a0b346ca4f738afe11f41f24f718f0e1bf27b7c06701150fbe03583ee9ea700ec07e8f529edb15742d342db836e0b6a7b5c1b70496079406687291ed31ef43854cbd802200340a24675801a051a16dc57700be079a16bc3bd07d105d616d834105ad05ae0a68cc302d6350a0a6c16902ea33120a4c14d00320522338c1bd008a07520b0c161198a350c0a98cf282c319c46618161197919c60b6815519d517ee33a852f0ce117de2fd852d0bed3d9e27286d10a393d9636d851e9ec715b40ee4f618b6a18627afc095016d3d7632285690cdd3d6e16c832a9eb304340a34f578aca10942fd4f558e8e1ea20e4c1b5006608bc0e44c7b81ea03e463d4f53812a02ea347c6ab0db91a2e34585370d1d3d462f786d89cf7060473d84d09e970e4475e4521835e3d2a28fc521096a147a7a7c2e71e9b1f7439fc7c50e7d3d2e0d088d69e9314ac30c4f47834206bc0d689c2876306bc1d84f458a0614627a1c1ad0342232a7a0c09501713cfe0c280b8888b11143254f3d812a038a79dc2c102493ce60e0821f00491d6602c87589e6f160c30b4f3587220e9a799c01b0a893cc62c08e47876a0f8a6f3cde70d3e1a746ef4de79bce1a8c7234f2f876a018c1f24f2d85460d726ecc6950d263762795c1bf0b1e151245dc61f0ded229e2c7806903e9228e45d88a70caa228a45dc6570cb622ea794c4571e2d1c76041871d1e4f1f2c37c47378f7a1cda792c5a103ca3c8e30f87a29e431f243994f1f8f9e3c7c0414759876a0f8c04187591e3f1f2437b4f1d982a3c6e3488c189e3308741304b2f979a0ac459747738f8a1dca78bc3bb00820f5a324c5450d5a192426847cf876a06dc392875903ce1a041f246ef8f9e1bbc3c5850c8f871f4c35286f18de21f0a78ac3b3078d34c63e487589a5734ac69c81fb1a6134ae10882051a553c4e17089fc9e2306d40e44f0f9292068c4664f0d80ce021a65fc16302ae05bc65f4f0b84c2186a784cb6b165a058c0a78ac700ce2d0a556cf09155a053c5554f0982c6055c58a4f0786d21aca782c5830b453c0e0df858f0a8a00740fb46478d5a191c2684f0198fa03c464c4eff8cd21b0a060c10d024d02f605e800f01813bf60bf8385026e063277dc17f0712032c0c7465f8cca197c2a24ef98cfa1b2277bc36b0b8e1ada3a6c7910f261d320cdc18103353bd62408eab0e291b160d088d8876306b44a9412f89d61b12094c129002204ba1d7c1bd007e15ac16581da811f0ec419f83ae811b023c006808c9de7019c0464ef180960f4a374c00b0dd21b9a777c5b908253aee03a8eba9ddb143c775c6cd1dd31f5c3c44ee78f1a1c3e3e2870e9dcb157c1e84ee3837e0bd40fb4ee18a9a072276fc2ab06b93b7600f81469db704340a54ed9877606f402680249daf04540a54b13843a08f2588cb131622134276ac56d009a0f52769c7870ea93b463e5871c9d9f19143464ecd8b0e0fc2391c10f06b91bb637687228137061404d43eb877a0faa760c58d0b2a098a388cec10e213b2e2fe82669cd31bcc38b476d9cd21db2764c5b50c2d3b1e21e87690f993b160df81f89d87044c0a24ec18fb21e2275fc53d0cdd3af610e82669d7716441f8c3bd07e13ae6756850e9d6f0ef42ca83f08e0b1ef43824eb586e20eb23b4c7d90ed11ebe3de87ae9d67138c2154eb18d561b12757c7cb0ea51dd63ec87748de71bcc3b6472f8fa21cba756ce610f151df63c9877c9d571bc43bc4ea98eaa1e1c3904ea789d610c2752c36f1d053a8e3a987cb0f493a860c0818501c53a7e32b83690d693a762da85f29d370c241d34e99843a098a6bac59d11cd16ae2d5869d0d3e350a2d5cd450d4235a22d4c5a90a5616aa6b7cd471ade1a8c6ba4e978a6e14f430b4e958a5614b430b4e9389fa3992748c58b0d113a3e2c185a89d1b1f5c3e64e8b89fa180c3644e8986de0e9a743c33505cd3a160e081c306b9394672883a09d0708741214e519ca21b32740c41109a139fe35583770bde1b1a73ec06d01c539ee08a819a8e7b1f4439e4e79877e0f042684e77816a073c1224e75857e39ba1f6c07507d939ce1518e6e9ce30d944b14e6f843a0dcc1ae4e6d9cc21d2a735c55d0b45396e2b483d68e9f1c6c30fc7c90e49187630e85350c3d03a60638e5a81cf039c00b80e88deb1bd43a747978c0613f433f86c88dcb1b943cb85289cd31eec3ef47318f761cc2733c5010d99399630186cc9cc70434012419d83020672730c7d10f9d397e3a48e5d8fb21c4272dc4ff02fe180c1c686cd031e39663f087198f261c623ebc7d90fad395e257843e9cab0db41d34e5386e608fa728c7d70fb21d22289c4f10a1d144628984ab0a21393e2dd835709a1) (q (ReplayFast.packedGroup 6 0x1bf662a8f850df91f160db8f808f07118c25246fd98aa1bf47c847798ef21f143c146fd9b1a3cc46c286fd18aa00047bb8cfd00ea04340a582f91b2e129423286911b293dee2bb8f929eab01c41f847b98a9615c431485a08dfb363462a8f910f7235ec6c586fd18a934b617c868a8dfb016400083fd0432129423186fd1a5a362407d802f01051bf602c800107fa15d410c86fd0dee1e1c3e4872b0f9e3e240fc4f319f2e3152793c5931e4d1ee66418d8518aa3cc43dc8cfc9e633ddc62a4d8f8002188c31586291f1a3642641c0010d3e1a646ca8d970c8a1ef62c986868f730bd4039814b021a3e423dac5630b6a1ae42f847ad8dfe3d542d047438c561682394c0751d991c3622d84d087db0ef41f6470b89ce11b2308c58707df0ef41f740019b1e000417ec58705ad000617e80511b160ed46c7800118aa019c034806519fa35ec64f81b70b0218442c185851b26365c128843908fa0b8c3a14611800231546c78d8b011a03b42d3855b1b2216a417e8065193e01a46bd806719fa01447ca83e7849616040db83b5087218443da87b90f7a1d1c3ae87290e1a0f9c0f4813f01a1184621c85af0c4e1842000cd8b0002363c1fd83f70e1636323adc7cb0f591d0e0f48f3107cd0bf66c5800105fa36341fd83f318aa3624383c041011516ce3e4870685fb0ed46c787430b5216b404586231996010401d8d8919060bf42b785890b0616146bd8d931b2e06dc12680630cfe07a439387cb0f5a16cc3aac22d0aa2105c7d642fd9b1e16a431185a70a8e156c6c8822d082e0bf43aa87870f62172c2d78f948e8700046c78c5507ee1c2e6c483e91f211a0e79082948c1706dc7d745ad807a022a1f4c55f07d10bf62af8d890a8e0bf401b83ca88e700940698f5887d3118c2d640938fb21d0c19e40019b1e024c000801d0b0e0fa2000c0931b1e362c00080691af601940338cfd00a234b4239815b1b1911ce64f8d2d01ea33f40c4824b0b0206dc0a78ccb08e607a416e82e31b2e16142d3852f0d1111ce1da87270e521f2c3de87530e160334001847309490b1e1638f171b1100066c780930eb631547bd8d7b1b161604305806d193e014410180f31f261c943e486f701061a0c0008d8c9f2706dc1018f928c17182c62a42fd8abe157417e8d889ef73154039860a8eb71d6c0338cfd1ef636123adcc551f2e3612239c2c71f3d029e2bd84391c8d024e05380ed01263154042803b190603e469640a79b1e3b34053446f88de12dc23940a79b16024c62a8d8f1f6e3efc67e81091af616a4046808b0076320c0208d89004e00442c08063076a3f041f2875b0ebe1f2c3c387030e56040c7dc82dd197a036c47380a712293ee62c08063036e07e40f480a7849a09ac6c98fb9014d3f060a582f90cfa365a7dfc08b007a3ef6665814f1a593eee3188f0487af0eec1eb4fb79f6e36127dcc4170c5a36427dbc08b007a332c0b28d2c9f6b0b740a540cf819e3da43ae4fb38b0a16927d8c03b01153ebe0f282991e433c843924f838b4e14bc34340939f06024a2a7c2df03cd108e1dd8422858f118c232854f1b110b0616382c106b93eb62d785ca9f570b340944fa9888e13427d3c5390a7600927cec2ef06b93dae1da82e31ee607e4798cf6b0ebd3c7e1de855b0847011c21283d4883b108c20e84d085fb113c6ca40939b1e024c17e8f9d0a8e1c062c485a68b6716cc6c8454f8aaa365217ec54f1e621c0217dc2fb05fa0d72380c5231b16016478f87009f1b3b246c94f878c5a3d82380c54f0a8e1c0278fc5890b0a35ec6cb8f8d0d063c7a2a7cd910aa236242a78d950a8e3e341dd807b08c20f5c023810710cd024e6c78f8701251e663e587990a513e960df81f69f47161c7d0c55f0b4d3e1e10a8d851f0e3e761018d7a9f23332c0b18d2c9f0f1624771860b9eee33f2049cd8f0126182c798c5870ab61c02793c2f703ed1dae1d9802f07911ce63168ec88c17363c30580928b5b0eec2d6460b9b161ce46bd860b0d063e32305c581036e01643b581e504920ed404187590df21bdc3e587c90f321f3c6cb85851f2214f432085290c16364c30dc62d0c351dae02c83b50e5a1c943a387c90ec21bdc1f28083092e1a0c6c647398ab61624380c5b30b491b9e32286b90cd916ce3198d988127363c76680928aff08941ae415d9e4e1d4a049cd911b1e362c1da80591f1a1a0c04186ff0dfa1d1c3c387610e56024c16e81f91af605746c282f705ea365c7b98cfc82bb363c2bf815d19f916c632286868b5b012c1eb457f80b21a0c04186fd0f0e1cac04982dd03f235ec37f87470ec20ed47cc8d970afe19f41f241f9836e16040f3409380b21a0c04186ff0e8e1d841da807b012633f47b98f8681271bf43c387390dee1f240fc8d85012616b46bd81098b123b8a049c6fd0f0e1cac37f87470ec21be43e586e70f320ed45c285851f3235ec346814b036e16047988641003e042429483e503ca002c2d785b10b6613dc124824b193e10fc072876b020e1f4404e8701012507e63458d970afe1f3c34a8d7b1b2a15747ce8589037e07e412482990c46168a7cfc44908c60f246c44f9d873e34b27ccc2ff0d151a0e013802f00563e622d6cd970b0206dc1da86f90dfe1bf43e587470f0e1e643b0872b07ca079c0f28683049214a42d685af1b263e6e2c186209f33) (ReplayFast.packedGroup 6 0x1682770c4bf0a313b5603185810f893b0e02d824b0aee182a73fc03f041139ce2b681da9cb70dbc1d3834b0485393e2b681d88e1b00fc0ea447380820222219c57704160792216c42d097210ca086c10d08e5117e22f870c9bb30e3c1d44d9988f6365e28686e30f15033e02e80a7049e033a6cac59303e9364e15584449b2308942a249c9831211f44e44d8d8d7a17da6c5c46707a9362629a85f09b0b160c39c4d7b8ab616926b7c56507a90bbe177814a87570e441d54d2d89c610a253fc121022d271e2aa8ece936f26dc4e3813714fd26de09d8139136d33f65078139132d332e12581e4993f0104641c55f04b52e26260851c970f01a40454b858b0a169a526c393032d229e04b80b88fb316147c1413f94c204fc52647d180d202223e7c5850b611f2e263842a8f93138c21586e989821462085c503033100c6085803101221ba23ddc4671cb51ede5c08b8309a11e863d0854b006e1e947578ece8f6b016c125857703c91e862a585a08f3f159412d47098f3616a2381c6310b51028e05187030e111e7674b87788f371b5c0474793872e1e46281819c87cf016c1f340d18aee03423c3c6af1c9d16ae2d58d6e8f0b014c7bd47558c4e1d523c1c3b51ee51e060878f3a8eff1a446ec476f836a3b820a6c16f02991d9e3558efe8ecb13e477c47638abe168a0c7c17f031d07360da81cc839706d40e543cb87660f2a0c8c17f032106360bf818c831705fc0c541e9836e07a20f1c1b703c50f961da83e483cb06dc0f247618f261e423afc7930edd1d1e3c987668dff1d1c37f46eb8f0e1baa3aec7870ebd1d4e3dd87648e8b1eec3b146e38fa21b8a19ec7d106791c963ec872485431edc15047038f961c0a005c7c9001514a63d085288e871e7c294473b8f3a14a2396c79b0a5112ce3c284b28e4b1dfc25946e38f0212ca19ec74506790a8639d82a080171b8c00546eb8dd6002a373c6b90ac63dfa363c53d0be5029e02e80a68d8706f47b144458d5a11120e4c55303911b061df8eee825f1aac09746bf89fe3bea325c3bb1de119161c88e888b770eec77241178306045a209c6ad0c9507d60df81f483e706fc0f943d9877e104a0eec1bd03b9076e0de81da83af06f40eb41d9837a07620f8c1bf03e10f4e1dd83d287ab0eec1ec43d18d5e16ea1e4c6ab0d850f1e35586c0855b1aac35f41c383860ab20eac1bd03a906660c08198833f06040cf41978302065a17fc6ab0d8d096e1dd83d484830eec1e8410980e604220fcc3bb1da907de2758e7e83cf0d441a583028003079c6c5800100c635ec0df805d193e1bf40fc8067170e2e2412081f71b0a0bd40f880db04b60954761835d065a0db419741f783f2079c6c5800100c607dc6bd4247804a14e40fa424183ce362c00080631af61bf40fc8067010a00440a582f503ee3612104c2410686091a0fcc2090dfa07e40348cfd00c23adc6c542098dfa07e40348eb7000107e667e8d7b00be00040f3c6fd025701ac1f540d1840a1d4a002c58d07e1000637e80011b16001406883f907ea36346c48f791b2a1a7c348875d1b090346002800103ce36140688d8d0d2e1d72068c00503ce36140958ccb0f0600046c58575076a1bf40fc8d970d2236646ca8f791b1200dc0688d7b040a1d4c3e78d930f921d443d183c70412168420a8d910c461ed2163c5b50be1034600281e71b0a1bf40338d8b037e03420fcc1e71b0a34b400241e7800a04c40008d8b0aea1bf45c286a30d3e1a6419383151b1a36543c18f791b1207dc6bd81e703f20f2466541f785fe0002002ccfd000a3ef2003c349067e3d6a002cd8b000200141fc83f50e863632002ccfd1b1600040028d7b040a3dac6cb80070a8e15242a582c71b2a36246c684670c8a3dd433940079b1600041028f6b1b2e15d41da87531b26162c3b087470e5a07e409d83e50ebe1e1c3d38006800b1bf400080051b0a18946cb86910d2e36546c684651f5500160008d8b0aea1a8c6c681f7000a1e0c000869f0d321c946ca8d971b32364423286e683ef320c0fb8d848847159421147a9872a39ca14cc7370531097603481bf114e163c12b825d1dd907de37e86251b2e01a40df8d8b076a3dcc67e80d185ea07dc0f8858f01a2364a3c1c6fd000215242a58d951ef236223a1c7831b1118960348f26800f00042ba82050ea616846c986230b16001c3b0854f8e8e1cb2104c2050e8504ae37e803d0002019c086812b1b2a1a446cb82f91db5079e16380010aea1a7c34c82091b2a365c6cc84650c8a1b9c6c881e719fa153c39687470f52168431287791b25079e16386fd000215d4033810d03ce1de43e48d930f463cc2392c2170e850bfe34c8d970b260bfa0f3c1b70e4a3ed40f34eed83ee363e176835c858f1bf400085470a960b1a3bcc58b0d0d1d8600085750f52363a3a9c1b70ea51d766968d968ea709343148f24889b3c8c2d0444b80823dba068c2490dfa05240a581870022021407680db193e029c21c875d1ed203421f1c4f31dd90f2601b83b50e4e1cb43e587470ea61d841e383c907ca0f8c226844b09ee1034259877909013e16042800f01c9363e6c785a09f0306fc17b859303e53c9e0df8f269eef1e2c3b8c7d10ee13cc631285a09d9f0ecc1e4454f836e15dc2a74c5581de020a17fc2ff00021a7c62a46e78ac61b9a62acecf1b29))) (q (q (ReplayFast.packedGroup 6 0x8b45ea8a3f882e28b6516860f147d3c86126857d00ae0a5479081e4a0fb08b420b8900848f06fc1234b8f849e03ac56a4af1971e41f45784b8f845208b45c74b119622093c1258bb09623133c26284bd09962c041268b10a10306140c080eaa0ff060c0c2907e961f07ec00047f9961e0d141ab8243030606143fc822b045a41fc56e4f31830a06040758ea1049203b479848bb9176020a83fc1d9037a14c401247f9868a0d5c12187f89f1f0dfc1d04bf3a1022ba23fcc183030a1fe43fd802497bb2f740fd820f156d2f765ba820315652ebe5d78211040a2dd25d7cb8d03f62eaa587c183030a2bc45878025037a2e3c114834506ae090c3fc4b0f868a0d5c121907f175e2bc40c2818107760ef45ee8bf3006a16040318f8f171e08a42ac81fb1e222c3c38d4f8f8a620762587c61f199607947c78b0ea0ff060c0c281bf004a14c483f8af1210607645c7508384521fea83fd08320fd42161088ee59dca1dba841c4bd099e0eec218822b106a2ba41dd9081882e2f5283fc53120fe08b43fd507f83b22b7283ec22b15b941ee0768ea08ecf13a41ba87668bbf0b2c0eb45d38ba6177c2a250798446099a2eec3bb077e10a22e8c5dd0ba2151283bc6610cce151283ac4f320823ba42865073872e050c0cb50718352031c0c7906f8e221442836c18f20d71c442864f0f9bde31b41fb8dfe866b0cd478750598b6e0f62228c443091a1142134c38d20b10996134834b04c93bde26b8ef6a0d3135c3ea8ef6a0cf178c214503f89f640fa809c6cb1fca0c6480950658cfa122a54cc6570cb62a627a6c4e51e99418e26c8e9ea0c30dc4758505f86e21b541d6505d80de07c23b9c7730fa5399e1c68e66a0b70d9c0e3831d057941562b381d89cd30e2430384ff081a032c7344f4d8daa3ac24adc4df0d6d0cd67a688cd066a415447f895b12c60dc436a8fe304e224524adc50106d6170c4ad87db0fba398475586b7095a257409c84970cfa12024adce6512b53d364b088cd20aa1e6c18486d70a3e121c280838d1e9a0dc41b6892712ba258c32b867d201f1a947f286ca9e9b2334280838d1fc60eb41c78939136e256c48a867f0c1e403c7a686cea0b339640c84ecb81863b2a82bc56703ad41560d2895ea0a7075c2b5856705fd414626f8ef685730cdc15c504f866e0aea20cc40d0831122e221848b09011dce3b98450a09b17842eac5d50a89412e1c0901f89f2407a824c67d208f0e043654335866a2332822c77d0901410e3b087c6a08313cc7eb503f871a407a810c377204140f62718518a06f02bc81b503b8fae399627f838d1cc940e630286cca06f02a40125035816617bc3745033898210ba818c56507ad40be2808fd6a05b13743528fcf0d6940ae059810685cb077c172502189ca4082814c58f03e5409e0378266a04b111c08b502383d6036413050218da2400a80fc67d0d9540763e68e9ea03713fc0658190a03308f480bc56703b540561b78fe2a027196c3525011881a10fa374c6e9085d40260378024a00b019407550038bca3ac23eac7d50ec214223a0c67f1fce3f5a19ac1a520064014787833512be1b5c1d68fe3071e1e6c280838d122a24e409b900f0e821c64804500fa01e0784473500f861219fc175500d8206041c11e900b80ca3f32803c5e71d0f02cc1214335866a02cc4b0838d0a02401c08180c30d9a1f8438c8191027225724acc4dd1d3d0cd64ac895f12c2401c280838d0d9a1f6c3ee87e11cc21cfc38c8335011e0e9c36a838f12c624e426f85c1026e0c5433f8e870d6d0cd61c6830920161b544b184df0b823a7c35b8927066a395449c81370cfe0b9a805c501071a0eb47f1838f122a24e409b90098322032c4ad50078c06256a802c1a110cd400e1b78f0ea0030dc47f14fd387323f4a7ffc4910a213ff61c686cb1ff739640c74ff98b220b5a7fbc40d0ed93fd630786cc9cd339a421f4ff39cc23a7a7f5cfeb12ed1db6366876d087d3fc616c8fef86a208fa7f6c4dd0caa1ad27f5c60f123d3fa674686b49fcf1a947f2c6f10fb93f8e1c883ac9c1f12547074fe18722099a22cc45909a13f7e1ee84829fbb1a143654fdb8cfe04ec1734fd989fa3f5e1c3867f0d953f5625f84689fa7036c3c84fd181b6099a734ce6903213f3e37887d29f9b00fc045477d8efa1f823a3c7470fa93f2e2b581d69f931f4c37886a89f8f0f642684fc5847a08842f84fc388da11a47e0c04b0f3d39561c783291ca93efe02481d49f7b04c433b83049f7315840eb4fb780ea0faa7dac5591dfd3ebe2b0803f03b1398e0368e629f5716040f24f9f9dfe03dc38e4f97808602fa7cac0710009271e22789c69ed715b47b54f6980923da27c9c227020a02f2771c0731dc53e4600c81249f1b01242b582cf03b53e262a68efe9eff15b402683d48d83025c3604f7b8aea0ff40168f758a9a1eb229ec53d0a5a19ca7b9c54d0ae218a47728efe98ab00a40298c549ed701341eb47ad8f5a020a3ddc54b09b5192e231864a8ea7012c3dd44db9d9e3c5426d8443096710643a984b28f8b15f43e24f698ac23d8e16481da9eb7156478a43d1881e0f4279dc2a306093cc604188bb03c93c962b085a69e470abc0e64ea39e2a3a8c2d04eff806608a47884efb807e3dba77cc56b03b53bc61b98e829ddf02cc2164eed8ac20762772ced10f4a) (ReplayFast.packedGroup 6 0x2ed65b5820516a92eae101821917552e76078885a9113060443b8357069a099c444888301962c2a57ec501205e396477e4ad595521d6c14a4aa7842a2e72341c24d0d061f12078c0f1038a03ec07c80f5154e019456a40f1838a2b6c07880f715fa01945574ae18c52211a2efcae10bbe0fd41ff8bee95c32f4c5ed83f917b1177e2ef8bf08a6714c429980248bbf0fcc60f41c58bbe071457081bf06ae060c1a281851db2301c5da83bd004a00fc11e8001042223725dac5df180e071457081bf176a2f540c08beb07ea2e3a76cc2271db200fc83f4ed995d208a40004c138c6616922efcae10b12177a5e8cbd116e12ed60c18185077601040124af586ae0d3477f4ae1974e07140c184bd09960614570820503f608046038001177a06f476c803f1ed20ebc0128bd51652304c238844f10292b860e28183030a2b840de803f15df1fdc0124ae195d20d5c1a2823d000208a446e41c586ae0d340c2818115c22b0c5f58af5038a303c5778263174e03ac1268101161610e444c4aef976a301c2c481c506ae0d340fa8aef04cd305e0848f27167e1e0c60b41c5838a2ed46c28c069f3f2cf40a88b269f1308f42fb4f7b866a2d6a795c203174d2b867668bb5180d2b2e5708bb117462b2c5804eff84c64202572c029005e2b9275fc5890b492f461cf8bd09d6f0d141a683a697f73afc2f94add8a2640ec3c44abf805a00a456e4abd957e0fd455e4bb595862ed45fd83fd000a2faa5fdcbb5030606145fd8ed918532b0c2018bd497f72ed4561821907fa2bd45748c0f00022fac31482291f121c7c39b8295049a3adc5d34bf382a22ca25dac181171f0cd45b04b8d97a62bc45be4b1b83922cfa57ac0f715d12bc602c8f7a95df041c7504ae780c60342565c09101e2033e21c80ce9567163c30b4aa984223e22520c5b51e5528fe17b868893df073c11e47f9830606147d347638a6a17e22efc1c50ab6169a170c2e113dd07260c18181028d0716605834506ae090c3fc81c515862ba41168041007a07245598b2516b623740fd820d0422053c5d08bb517b6042459d41c9897a133c020843120f9071657481c501ee08b403d87f9068a0d5c12181c917e6301c026862b043200047c4871f0e6e0a541249081171d072626784bd085e03dc116807b068a0d5c1218107111d071611681c90ff2009c1a2835704860d4c2ef81c50aa6083c51f876300b23e7c1fb8bd51826012c16c8b29056e23e23b1ca3f0b0603dc116807b068a0d5c121885d02023e543b1863117fd1d8e25e834505fe083c2a98eff0e423b4c116802706ae090c5fd84cf097a1d8c2188bd3082e0f2c32a8a40947f15747dd8c1a8f0f2fac1fd8c028bbf08b41a283570486060c0c280011db212f42678431147d05760ae80828b9706140c0825f01d507263fc8013002a0d141ab8243099e13141a684bd09961e1c2e5826303922aa41078219042a2b2c1a984cb15ba2bbc57185610b123c9c2ef4acb897a133c3fc835703922aa41078acb08620d141218bf32111177e2a285df08252b2e026800095532b0c1a2835704861fe426784bd008200fc2188af1147f2fcc48041c986ae0d342e5826704921fe41a28243030a06045548b1b004e28fc31381c9154e010401f8ae515e22b742a882951e221d6e76887348393189c11682950e6a1d6c768875503922ace565804d00822aca565cabd007e2df251fc4cf097a2bd4565822d008210c451f8bde95530d5c1a685cb04c609243fc802715ce2bc455485531e221c7c39b8b8d052a189c6074b8d86ae0d3483d826695cf0d5c1a685cb04c6099c3fc83450486133c0c184bd030a060476c843115ce2c6e07680e295cf01240c281831db209240138181163630a43138b8d15ce08b414a87350eb61d54592815102d22cec5da8cbd85ea32f2573cae507ee2b9a5c6c627030a060c76c80830df21bec7578737171930a657a8bdf045a28fa58dc18503063b6458d4b8d852a08b4572855117e63c5258dc05915ce2e3458d8bf695cf2c6c5734b8d8c4e08b414a87350eb61d545e98b1b8b2a3d52554caf115ba2e4c07b8627052a1cd43ad875516fa012c58d8a2d830606040b4815116f22cd417a81448b97420c2e58a2d15520d141ab82430ff230a45788b8ca0db13d48364b8d830a06044e7824f01d62bfa554cab317ba08640fa8589171928b62e59083145a2f74107821103ea16245634a2d945a172c1a2835704861fe48418c290c4e2bc40c2818103921c7c39b908d211603ac554508b945a420c2e580f715e206140c080eb068a0d5c1218b8f81fe2172516c5cb068a0d5c12187f9210630a45788add154e083c1a28357048606140c08b8f139d172e1a2835704861fe48418c2915e228b456e85cb042207ec577908715c1172e2a980410c4e16bc01385cb1e2128b625e84cf0ff20104218834506ae090c8418c290c4e16bc5788a2d2116154c0e485cb8e3e1ebc5f985caa11b093c0788294a11701045be8a3f882e2762516c041145a28fc5be4a2d808208440fd8a2d082e2f6c8438ba098532bc426784bd15ea2e4c8458acb008210c45ef841713b208440fd8c28a117083c46e5083868a0d5c12184cf030612f40c28ed90862420c5ef907d15e94226116890098532ec461490878b1207d2841c4bd099e06140c18ed908620d141ab824315d2)) (q (ReplayFast.packedGroup 6 0x2e8c1fb802717622bd42bd8b0101e62b623dbc0e11816000c03c872b1b0a077c013800d15ea2c2c3d3c05703be03cc3d1c0830dee1e1630f8ed88e5700340e280470b972f541fb8bea81c3000c2c38c0b175e306a067c11f10c101de13381f4800701ec6058aa70006108c6148c0680ab06f402280248007301c553807b181606140018027005e00b4070400380062a9c02a80770b960ef438e804717a901de03c805100ee033a02ac00300f201543958051019f01c40678ba68e5701542e5cba700ae01e42bb8f31019f2c2c07988bb0f09015600183bd154e01dc38e804300aa03b407980cf1d422be2067c5cb077a1c7402280770a9601e4607872b0ae218a43d287a11da2033a2e5c0770b961bf60798b0a80ab01e400183bd0e3a2a9c02180450a96015403b807b18161bf437c8eaf1da21edc39585cb00023e4c3b746fd877a1c7402180450a96015403b80830dfa172c395c7b9181d1bf60298b0a80ab00343d287a71d5e3b447b88ecf0106015406781c91629033e3dd8a2c80072a9c60581810006033c013802f005a1bf42128f7a8dfb061405f823b08462df2070cbb3017e08ec37e40cf80f601e4605818501c2033c07680b9016e1edc113823b0eae1cac37e40cf81c2027403c8c0b030a2fac02c80830df23abc76887b7017e089c3b787a3019d1ede20a8b0281c3302c2da8079001a010c3db8aff082a02c40708eaf16072c0c5d947b7808a010c023800d013a01e426784c5097a132c11380af01c23abc768876f0f6e2df43d180fb16a10386070818303021be404180f31d42051c57c815115f503860c2818100b2015c0298ba3160e097c0704aff808a010c023809d00f2060405e80ed15fe1be4041805900ae01545938ba3167a05a465e8bb895ff01e46058ed115fe2c945c68b7d0c4615340e585f5056e158c5f04aff9da23abc03c854b1d9e1e8c5938b810f77047c0e547a380f205f402c857501061d6437b8d31178e0f92395c6ed0edd000e553800301da2fac607857500f2302c314872b17663cfc05e8027008e01141138b7d0a9a3b92395c57500b2027403c817d005e1ee43d287a31d5e34c472383e5086e10d43dd4003954e01e40c181810e5606fc0018aff17ee15c43148b050f72152c3d287a71d5e3dc476780830892014402a8b3d028a0bd45dc81691f162c9a582c0791816060c0c28bd30776011c0128b9b00a23dd257fc09d00f2302c0be818500b215d43ac80830df21bdc7b88eaf1da234c43d383e515fe2e4c5e38bdf160a10943b78bdb844e02fa5e3c4f70a962f1c78a4b9389ee02740be8047008a2f7c5c9854b1eb62f1e20684da95ff01e460586290f722bc40678047008a2e32067cbb3030a02fc11d8000800706fc6058183030a009c001802f005a2c145cd80cf15fe01bc01283bb17a92e6e26784c5097a132c0c287b717362f4a582c18517be2e6c5c94aff830a2c1457f8b9b884a08ec05f472b97362a9c607805700f2302c0c286290f8a0344341872b0a96089c7b88083004e02fc5d9c42517a92e6e553807918162e8c5d8862915e22d1c5ba4b1b838a0d5c1a6806f04c62c6a553c1c5154e2e6c06c80f100f2216a5cdcaa7163701ec5f84b038a963c5230cc5b50c5e1862553c07b154d2b6621c875880172c2c59f8ae9174e2b6401480910496002a56ccc5515b12b6e75c86b695a33ab435b4aa780f204045ce45d5974e092c5854079981601e45ed8b1b158501e66c28b1b158601e42ea8215178d175658d8ad1168e2b0c03c81c5154e01dc581806f15b610e42ea4b03842a2ee256dc215160517565688b47038a2c6c5618079154e01bc078810110d501e603c8b1b1586361456d8f2a80f301e458d8ad1168e2b0c0e2807300ea01b46c28c1f173617541018ba29737080c58045d5838a01b41a6807306ae09840788439162203fc44c407995a22d1c0e28b1b06ae0d340c085d50b0e16242c1807904c62fba553c203154d17565688b47038a0034776855b03b6007458d8ac3069a0d4c2ea8305173616943198bb297370d5c1a6806f03e6361413345d5837a156c1a984cb0596104c2ea85a4968f01145a34ad196362f742c48b9b175e2b425cdcb1b17ba083c2c48b9b175f156c6094adb86ae0d347c090271e4d2b6656d815715b12d0e2cf833496372d0c0348b1b174e08045de4b478ace08ec0ec4b439f62071259dc68706092cd65858439181d094607e81c4827f094421c813f13592c6e1ab834d097a132c5d78b1b00ca01a4035806704c22ce457d8b3d040a07ec1258b43166a36147d78f69075e2d1c83d8b15169611c421c8b3b14bf113c52f4b1b96362ebe5d7900d801a00ec0e245338306061429945418306061429f854100492ebe8068131068a0d341a9808b00d22ebc2ad8b850b520c1c31983ad065d40362b3900d03b141ee64f85e70b51403611d8357068a4034046400b80161bda81dc357068a061405c80bd008a08fa38ec183030a06fc03b80248b670d5c1a28185007608fc05f45278ab200e438e8f1083c7133c25e8185017a02dc0238428827b01cc17a81f0801706dc2d9861f03ca078c0668527027a002a7ddc7f907e13e9e280818e9dff00340754ed9981e1f145d34bb384062eca60fc20317612fc60c08bef820e039a065ca0b13ca032c4cb4bdb8432301a5ecc21916d5) (ReplayFast.packedGroup 6 0x179c104412f8bc604ba5bec4fd1fe92dd64f580c513392afe1bf8ae48fc72afc3f14b678bbe3ef40c64b5d851623c25adce671d963e9a5a8c4b520652cfe357822106b9063e280818e967b01940444b3987fa373221ec3dd08792cd60c182a51cdd2c6e06f8b1a8e8f195424d902c883341443a384189527031c5494b29839e3d0220cc4df0b8e1062593c02101c52c961a8834306ae2bea58dc0dd00492c560cd8e7b02952c46153841296170b4c16a804903b12c1e26f896a960b0a940124b0386e639bc74282a70a892c06145828513bd2bfe1318af704cd078e25e84cf03c610ba57dce851b220d721bdc37f06f626e257cc0451dd92bde0378fa495eb0a9c1ae418f818a063a56cc37315b12bc60e8820895df066c0ce806d01c92bb602383d4803f007c0a54ae9843a0dcc0018e7504792b9606384ff031d2b8e0e7820895b308fc56bc2bf06b92b2e1458291144d10660508418957f1bd41d04abd872e0d724adc5c112b52a9e10e8e52848b0d441224a2d86e607444e3c21d047d22ee30986150a89222627890708ff3139481a47bb840a3b0a3dac38b207105760d0815c8197032c603412d825a2af23d3c5011ff91e8e1088f728f0f084c57842ef82260bba02dc05b19950a860dd82a08bbf14042ef45d5870e17523c2c0391eb518662c586188f0700dc4e3475980ce3d6239cc56103b51cae10287b48e4f01843c1471d87261e4237ecde70d221a6434b8ddc809715a402546fb809a393a37cc3711e991b0e02686c28def135c287461b83f2108c11e45df871a1b2a2eac4f91fb91506279850c8a473bd40c644db89f604e40c644c589ea143c1f187890bfa39747a580c3031d11363698eb4886f140c36b851c8867143477486ca8843067419a441b84c6099c04a900887cb0d947f643378bce090a175c5ef025d0ba620d842109a10a66175833705d1094602b84328097012c6c541e580ce3b6a02ac183030a01520aec1a510e104b61fe840317a5039e00683f081a311340f2402980da03aa005c54b07fe0342001c0031586002c014807b80ca0942014c0291806302c014807b01ce01a4033806b069a0d5c130807917d6175459f847713d1039e80681c50ff2108c1f88beb17aa0fcc60140e196b62d9c1f98b5c80f701e403d900d030606143fa8aee80f70d5c1a6818100d2019c13089e519fa01ea005c07900160714078834d00d20d5c0328261025901ee59c824b15f5002e80680291816061405b815d0846089c00587f900a201ac034800101c2177c2c1807a81c3061405b82271e7e105403c80a717a9002e605900d0846002c04440a78ab2039a005d00d1e7e302c0c280b70bb6089c005805100d20194053807a80530384014806b201a3eea0bec0b30be100c609b8b308053000c56180291816060401881c508462e3c065cbeb07ea2f52018cbeb00ca2c2c03c8029069a01a41ab806504c2019c028818101960ed403c8c0b07ea2f545d38b3f0aca3c5c21181b70f6a118c574872700622ca2014c029180d05760c2823b016d04b62ea888281cf00e437d40e180062b0a014c0290b5101ee03c8c0b030a02dc11d800117aa01dc3c2871a80ef00e42ac8f108053302c31984c5097a1474253400b830a02dc2f380b8800701e46058183030a01ec00180770016038407381bf0b121ce42e583bb08460094078806f0051039e60580031b0a002c0708787174e303c1268c0b001603846078357069a098c001807b0b96108c1f481c501e2039c080806d17e62cfa073c18101ce2264585843917d500a60808888801700a40058bea814f0d5c1a68f0a8017002c03b800300f2302c1de871d1e3e05740968ea101da05f45ea83bd0e3a06140c18025037a029c01780830df23abc79885231e2a105405f82270a4e0002053c0a7174105f602b8ba6825b0ef403b871d025a015c0298b00825b0d341de80770e3a0d5c130815d0a82002c0018c0b1e3e161c03c861b0259029e0c28b75014e0a64293415d8016000c6058f1f077a01dc38e807906ae0d34028807104c204b42c38f86825b1bf45ea8ed9005e22ea053cb75174200b40ae8f5a801701e403b8029038a03c4028801d17d61c7403a8071001500a603b80030306029c014802b02fa2b9455f8ad707d23da45768ae3086e04b416783e4886f000c0be80a7005200ac56b8ae507d22bb455f8f6915c6119c1f2c6a115ed05f6053802d00022d1c60540a78f761cac02c807700f21e8c0be86fd01061bdc6988b0b014e303a0becc0b168e06fc04e8183030a06040378f3d004a03b41dd805900f2020c37b8d310df23abc0be8c0f17aa00042bd8f5b0ab21d641f2840d086e136a3d1c05906ae0d340c082630f4e039c07687a28f4f2c2c3d38ba68f77000c2c187ba8f6f0074799472b9816000c6c2805900f203c404186f70c3e302c001855b16361cac2c487b70af616943198c2c8f6f2cd43ac472b87b62b2c5888faa8df73c547548f10853310545ed4077801a000c1ab834d0f6e162451680771816000c07087b70e56003403c818503023a8407580ed04922a9c3198623004e2ffc02c8ad901062f4414c86fa95b3016400681c50086009c0848ad90dee34c460b4ad9810601647cf4aa78b1235ec6054a2d80061edc2c487bb8e72302a3dbc7b701c2302c00180791b0a00340e280471742)))) (q (q (ReplayFast.packedGroup 6 0x1bec82b867108593fde274865f0791361e1ae82ed04c12a8e0e38d868e2b0e1438a4a778ad619ba361c6c3154629e2361c65714ed077636181dd0ace10a2539c31f064a29ca07cc0fb01f230c260bc00f182d3fb6007800d01c5070e0ed80190a5e070a78fcf1f17a53f9627e80c91fd92e8e27e86031fed277e24b8ba30cfa16744dccfe50d4d09f64dc89df202a09f265ec3871979063e1c5818e85cf0e5417344319f96415c33886c31f7e10c253bc65514ed3ff67e59057078d3fd62e18ff48c9316443244451823e11425c9cffd17251c5638a873f17413ff638a873f0cfe2e827fdc4df1d3d3fd632b86b297430a7c1858ba09fdb183c8084bb3871a2ecc80f4e9d9d3a16d47a442eb86ee0baa7eec37706b92a8e32d8aa29f930ddc2f78f1103ed379e1c68de69ca30e047284fbd9cba1f5c15d4fbb8db2405265ec4f919793eae08f897c9f4f0da44ad4a9f953e29b47cfc60314c52a7e3028a9e9e9f04ec7a74f9387263e2e1b783ac9f0f0e047b94f858e923e063eb901e9ef7161c2a24f75872611327b9c31907413dc61a183a69e9f0e1c3428f4f0ba92fee2b18bfa9ebf07ac1304f5b85520d727acc5fd0ec93d3610e8e83047e2d6e022873885cf39743eb8b6706a20aee1c68b5a82ab0a7c3ed87dd0e7a1cfc37882bb05ce05543524f3f807a0492799c52b0cdd3cc608981c29ce701347394f2b8aba19ba78fc01100320212788c243047e270e0228ef884fb09f44e189ea9e072f4436f4ef5808a010c1684ee587320e9a76cc39108992ace2da8ab29d9700340934ec386ea2c2c17f4eb584ce098c0378f3c9bd31a2c6f44eb18042005405b4ea98a020e340c64e7586ea19a4737c4e905fd35ee1c68fa680f335ec03c443189ce10c426384709c9f01042164d918b3a36447f64de78742397c5c94ddd86da3cd26c8c49b0caa3f226c5c4ad090136162fe80c304c935ee14088f09a67158c2f94cfd8502281a0e0c1c1037e098a665ce67071a14047fd4cbd8d0a1b3a2bfc6af0afd315629a85f28287050c0a08024988730a4039826095eb1ab457a4c2d808601140ba4a498cfe250a4efca4913be0a245134a4985020a3c5244c2984ce098460fc58f1f49305e00680e480f301e44844aa189362a82327c64f0dc9303e3be847e98071c545ffc70f02ed2fce27c86850baa1234221813b20892d9e280838d1cba1f5c5b3407580ea052a55ec2a31579184e27d848d0c252c2e169856716152fae1b58fec97b31f8436747a7818a1e9a572c38d15c92f4627585e305fd2ece3f0871909b52dd6036814496bb011c7af4acb87260672558c4e70851148e27d852295271b7c75849b99596281c1478a968edb2fbc01d8bb28b9b3c345f78069060d0e0e27e876c85870194034826080f301e460141f386a20b0c11f41ef864a0c9c503407991e207bc0f985cd072208744d885d90bd616f480a86d306521aac03c8e6f0c6e0a9c1c18f051e0634aa1c1c1ef03e617341c8821d136216f403c86ab15d24054369832901da098c7a5838300de2fbc61449b18d560dcc56c823f097a0b2c17f45cd83de17344f589b10da609f24d8c5cd03e60ca41b983ad0726303a2e6c5cd138518de1b982bf17fd17362e6844d03dd17360f981ef06960e8c2e685e5138517361b985cd078d07ce32281f2875314e429f8616870708742c48aff06e63c146c281d1047d07ce1b98bd103e6267413a89b083e707cc1c18e5513710e0e0f783730da60ea41c78a5104ea28020f9c1ef05ba0e140f989eb031e140438c87e107061b4c2f2867f0d9e17f431d41f385ba2ac40f781f3205216244e186d30bca18da4e1c275051e29b20f7cb5d03de2dd41c8839913860e5453e867f15261e9a5dac67f1bd12ec633e87a696eb300c0f7838f0726303c13a8a5115fa26c2558cab116ea0c4c6a04ab197d62f845d846138886148a0f7cb5d12a630b460b8329176a2fcc10e80ed0c2607bc2c48c1f181e01f45578ab08c270dcc5f98c17075a0ca45da81bf043a3e9457f801d00d223c436c86130c622f645574c2d97e62ed460b81810652087407688f115ee07bc2c48c1f185301f4558cab118a239bc10882bf1885307e1b98bef183d2bde7718af7032d2ed61b98bb50759306e1fa8c66976b306c5f9821d04c23a641b980ed0db218bc3188ef1047e3cf40de801d0c262ed44784ba7871a2e9a60fc9ef0109306e60b8bf303023a641b983ad0db208743178b6315b1305e3228bf298270a8c1804c0f933a2bf4500417980fe12840bc4c0396ba254a5ffc23506b92fde0cd806d03392fce48e827511e12fc603e8c4c97df00ec0424ac99576085c564427d84fa09d45134beb933a2f8633f87a697730d4411e46898b0a1a225d8cbb9136126e65288a8b17aa26e21c1c9eb144e28044ce838317612f7e1c5901e953f183c54f4bb983c22ee25edc0651f092f561c48bb097a7019c0a54ba7843a098474c80c30bfa2e9c7d34bd187260e9a5e3c26704c2163c581c0691f49184e51686130c2a2c0c45d4bb9862634ca581c6ad16052ece00b80b8976318140c78ba79cb2399a5d1c4f90f6928b62f08a2c974304dc1734b9b80fe12840bd4b938a023bf25c7c13b0d0a0a625c6c3650d692dce3478b728b9f08741ba85e505fe1736165823e8a4b173c29285cc848b0dcc12282d09703) (q (ReplayFast.packedGroup 6 0x10e44d6813914c11a5e6048bbf175243242c182010d0630422b6cbd7180a0fcc5f6454fa1ba153c5f18c850ada1a64348869714ee30522b6c4c3077a06f425d86af099a0d6c2b6864918312f8e3568be321b22f925f1c6990d222edc53b8be28a9f4374201812b158914a60db864305c614a42a781e8a1bb3024611c1bd0ac23dea346c6ad0b221a325e6cc23179a1a745e045958d5e1ab41de859485ab118c16a50db8d5a43662c88686a1af1a44718472b8e561f146088bed1f2a2c3253bc6ad0d560b2c53b50d58c4e1a0a134c50104d13dee35786ad077a3dea611c6a30d3e308a869c6ad0d5619b25f3c69f182921ee2b686ad0d562f9a34bc6ab0d221a5c5e6846110f5434616a8f6a9e2b105c78a4be788c219b2569cbe707ee2b4a420c67d1081433e1a3834f0d5630be1d386da8d131ab43444bcf88ca19b23a7c74f179e1a7c617474f8d321d3a612d03911ae068c4a94581984a16025b4cb5f07f22da2866cbed07ea2f5a865cc190d322efa2c0c581178143265d4806317d9431e28c868e8d2f1a6434b8bc0a18b14ac3434c858d5e1ab40de83bb0ada1512612c6a30d2e2f3a3a7c6911799160634c8c2480b716040fd805b0e9e01da2dcc3710b712b6e1158c84917f084411580770eb60a6a459c5c115b522c645988bf0b8e22c2459c5c50b8622ca3e5c4e70f9611c2068c57701a12f66280838b0d7e183c38c8bd88a4b0e0426c8524a18718141f150c18bce18ea85fc36b0b862b6a85ec19b0669424628183930335270e16589c2a103019c2d64f2f8b023cba667c0011ba60adc6674f4f89ce11a2765c06903e9301e00c8eca8fcf02cc1044695893e1442332c137070a2b5a2dcc6d50791150614f8f4e8a4b0d942a084330f161e5473086f5171a1a541d0444587421d34288412f86e21b4c09742ad90d60ab4439852510ca424430184d510da134c22283710bd21aac3f387e910ce12742cd85a91c32301c712861d1d2e0e4485e854515f616e42da866508c2420285ec2ad10e6180c2cd8e250b1a37fc1ee886e9f93071c000452590d60ab44399091088a1494175828710b9149643582ad073a141436f42ada122149442e82ad0da6219413f885a9c4314443a68f86855b424426a886d088a178c24f885d1cea218426982ad1c421184840842d082202dc0228001038e216a292c49f2122111417586d310ca135443685e31cea218418c81f70c9a14947e4885f217a2df27e4c3770bc6271a292c4d510da424422285e31cea218417586d310ca0c640fb82270c46136426b90bf0a4a183c42f87b1843a3f22292ce2d1c3a37442928461075e1ec46f98c711da6154401783caa17f424422282eb0da621941c084d510da178c73a8861063207dc32684ab0bfa1b3485ec7dd0de21a9485dc67d10dd175e774851087a3175c1e84665a12211141a081f710ba2f44439828310b517a62f4866505fd1dce27784910a1919764ac865d0ee542e60379086a16f0e340c850b58cfa120a780c38b086531ee63d8f00a143068c8504b0789b22c1a5bec38b16f942ce1ab80030b7a0d1412150b1805a0002262c38d0989106e0e0841a821b01b40864adb89b22b6a809c381202542be10881fb1b613bae0d287f2996b06944604ca389e63bac28645d3877a06fc2e949a7934e328c1268cb4a15b0dac35a50ab89b2209a854c5d51191429e00b800d017d429640a8655104d428e2318ab085ab118416a50a186fe136a576c017001a02da2cac5950a8910962128aeca0e341c464c488d911a32aa84fc4c7097211b284ec37505fd426e2799046a1330d2419f82d2a12f105c63e509583f6083c62c4b2986e608fc5948242a1270e041f14c2d985a3d02848c4d910e90576282815c94ff111c53f444589ae21a2153c2a70889423e2018dec957b060455e4bc38bca39d2564cac9042a08645e1508d89b2135442945d38b2a174a645c22b0452322a845c55d0ac20b4a7bfcf7f05a5422626b84d512cd05760ae85050a422162841c67f128107ce1b981f29d0b0dd483b82fe886713cc21940f981f23a12840c4eb085141fe235846d0cd6096a83dc2c920f541f60588024a0f707e483d4a7f854a29fa3b1c52b0ec541ee1658470a0e303cc626466389b2135c4b744458cc6111222ec6fb08d60b3c234445988ba1162835cdfd1c320ff46354ff186e63fc281cc1a50362232a81acd690aea3552819c56504812bb62b28aec93470d2419f82d8910f00f416c4323910e0c8c18889929117222c4d1502d86c60d9448640ef993231f40778c4c95af13d4835818c858b0b1456b50298a0a06c41d888649d0b31f407b8c4c98270d441a182d8910301b40378c1284df22041374b059d0a2c141ae502780d60412515c9e30b3e294a4eac24f049634ea446c0f318d509be515888d04de2752515ca2b13c60a0444b49a7849e092c6db4881a022220243dc5370a5619b243bc877134e09e4145898e90ef21e443d827310ed269e4d582751329268e4ca89ab04d6269a443c995062626d2137c26b04de221a4c6c5051e8e06940d8887a9117222c4c7826d1319222e139827f1345220e3b0851091032204445827f1105404614282790516273a806c49f0d4d007e00b801e910309b41398880911b09d4135888c85771f5c72e821d072a0aea6f3c1a31bcd362e6c58e9ea013) (ReplayFast.packedGroup 6 0x37ea647c539003a0eec1b68fe306521ff43fb8fa5100207846d44c2d985a1d6c40e8f93190b06c44034c2d89ca4292613c3bd1ab628441fa8d7698030eec6a88023002a049c40a844f19912b4e5698e7918022dc2611c81902721fca600c1810a3a1d6a569c80b077a30041dd801d002a022c5694c21871e3e2a60dcee90a112ff61df83bb20cd2fbe3f981a3100d2f9e33e901f0fba1bc424b86a6978b19f46b2484b89ca1aac1df83c11095210e30188290c0a069c41e9015108529de010801d01c6204c3f987e90c06031c65847a3805e2e446138c2b0f462bca425c18114ed20e65e2884b0b8e20e25e2c5c10b8620d25c9c21103f636d25c2c38517252db650b880a96bf1aac36d429384520a4c7da4b2b87223c62593c01d164d0f2e20a83ca942f2d7c50b8a1116552d7e50b83ff07e614e429883bd0b4e37fa595c3bd077637ac1fc8dee95cf08ac03b4acf8456016a53bc50309a128f61178a3c8eb73bac40e42938eb60a4a50bc3bd1bfa14e429885a70776285a52fc229191d28f620b8834942f37b41fa8e189427208c413853f0a62203c2f885c11c61267e1cc819c8bbb138c2ee40e190160ef41dd899f142e284c50480e0942f0ef45af83f514222db2509ca13077e0f0450b85150a2e134250bc3bd142216e2509c99f077a356c1f98a091ae1284629c85310b4d0cf629c85310b4506ee2018c1a837306e40dd833c941b1f5c5be4a0996c22d8c43d8d66933f0eec6a6487b8a2e145473c47b786da0eb2072c7b701c9214e22783ca85e30bc46c747e58a5614d42fa47a1823e23b23c1c0690b591dae697820f189d1d5e1b585c309b21ada393c639041228f20c4c1890b711bfe2cf859b133d1a7634e8cef08f2356234ec47708ea33ea33dc1f901661bea0c4c67b031232b465583f9194d19ee68b8d1107f234522dccd5d1abe0fe46a945b589c214622c8c08f074e0dc436c454f842208346e645498b6a3d242f8433780723b3a105c4e50b7100be1058c05005e32147398549177e0b2c60a869d0d260cda2a4c69b0d460cde60c85851811082e10583371811082e105802f1ce60d1c1aa83e921a10cde1058bbf17ce21ec017420b805e321473982cb0416164c78e802f190a082c2c48c08841700bc64286fb0a9e0d641a384c3069e2ea42a48c090b06304413181f90b52093419b900713ca02b40468203041631322a4c549005e306473982cb0d2230522a4c02f1ce60b2c0178c850b1616142c8854f17da30545d48c0918221524573464f98421a8c5e24217840a085c5cf4649898612ec863462580ae080c86a435b8dae129a105caef0669081e24f81b10a4906de5dd834f06aa16142c48bfd040e2e920b4c20b00ae0342017c02f17da308c6048169005e2fb46118c09077a1abc266835b098612ec0de856b0c9229dc8654169982a00d634890db183100be0178035181205a460a8219042e08145628bbf1752189478d41698432085c56283af177d00d686c85611df615845eb802f21b2153c35783590d5a0d3c25d84c9037a303437f8c110af616bc32785450b0a162460c8ba9006a2bac131824d040608045628bbf02d20ebc7b48b0d182a2cac238843914bd00d60db8551076a00d43a88d310dca19ec797464f802a3bb460686ff182216bc2bd8bd70aa200bc86c83b50a9e0d641a384bb0d5613241218727177e3da44e18b2b08e23054227878310a61f943274727803a0d641a7821504022b145d4816904ce421a37fc6ff0c62307237fc6af1e6d1a7e3578359069e185c30e858f04c115d62c7862082d300fc07e8f4081e703f45f7402f97ae03cc2b0869f0aa200bc01b854f0aea434c2248ecf14ee1d445df8d3102d22b1401f8f6f170a2d043938c188aeb046425d84c908e22832079c69f005e046486c854f09761aac26480f30ad611c46048575182a113c5108a130b821e82079cc090aea1a7c017854f0d5a1aac31580f28d3f00bc86c854f0d5e1ab43558c0d0ace17c43118f13181215d4079c7a10892113c3368c14810719f450b402f96563e345088449009243642a78c150aaa1a7c6048f690e723c546068a09082e2bac5678ac500b200bc3b587570dfe020c07680f3185a2c3234fcb2b14224364224869f181a15d47c68c150aaa153c31585a10f4a3abc3b58acf158928465088b2a941b1aac5068c149e2b158477dc6af0d563c4c2f84a119f1a30542a786ab141b283432a8a10959f153c261834f1df642f45b14035806a3c5234fcf8d182a1abc35585670be22b3c5df8f130d3e3022789c633183910d621a8724947f1ab42c98a3e97cb1aac36c42078606081c7894acf80923d8a327c64f0ea11a5e3498ace8a9f1a5c2a781f917ca437e56283f717ad153e34b854f21b23dac8648463158a4376595816316c5436626684bb08562d1c21450c997da2b141fd8c04866f133425d83370df610aa19bc359068e0cda83dc52102ba21c27d7c3b1205221c25f1cac507fa2fb234bc6971ce600fc39c854f0d33433460446978a9e2fb47e6808d01da153c86490cd0ada019c0348065003a1abc35684bb099206f46048faf0ac2089c2a2869917c6188c252907b219a1a5a864c54f1f9a1bec0fc8be301192f962a78bec97c70d64032806900ce0d1c8038bed0d332d041a7835904c22ea4261834f033e2c3430e8c110496))) (q (q (ReplayFast.packedGroup 6 0x285c24380cb103a039409780590752109c73c84ed104e13643ea83a28753202c50b848701962074072812f077e0eec21584d309e614243c58e61104e0e8e35b836b0ff504fe37786b681cb14e429885a70a7e14c409f80e50be904fe09f825d077a0eec7008e2d1be2388c1fa80e515c104fe508825d0b7a0e8c1d4813f1d4e149e00e801501150ea63698634874728440728838827f20cc42285c5108d039612e853f0a6218f431c86d30bf1016602c8b6c81930e2c30780c90705016624384bb0d56032c40e825d077a0efc1dd8059085216f46088bed01ca2c3421c8851106e13cc26c836b15a21422072c3bd17da12ec1dd83bf00b210ac07280fd21be202a072c3bd17da0974608857b07762f5c01780010d5614fc29884bb077e10a42f98623082a0d1c29c8543004203947f1863318121a642a540bb9dc60e9a02cc6ab0a7e14c42fc8059181a005401080bb005e0eec0008bd7147a2baa02cc53f0d5614c42fc8c0d027e016441a8247805e08ac000405981da00bc12e83bd077600046088bd717da10e420b822b161a2bac07e90df158a083c02c8526827f214442485c7106d032e29f853116da04fc36b86d50a2e145406585f30bba20e46058c0d1cf1032e065836f04ba2db409f85150a2e1b5c29c8021048e16f40018e79069e433c1d1909115de3b8c74c43a384ba29dc3f742478fda177481d81451cf1032e1b78b6d027e145428b86d50dae14fc29887ed016617c40a2887b03020d3406583a6828b0d6471540cb827e0e8c36b86d50a7e14c45b685170a2a1fb405985f104ba0ef41dd81451e263a6443d8ebf0196202a0a2cb6d027e0074010851507461b5c36a853f0a62145c3f680b30be20dbc29c8023002a150c3438147028a2104194824703b63fbc18341458a72150c3438a12827f008c00e83a906de3e4c1d6838f028a04fa1d4c3a909ca14c412e84e30a7e17e431d883a875319741d4820b109614e400e8015066a3db40458ea68cbb0ea432e838f20bd197629c85430d0e21046bc43a99026197421b83a910aa210c3a387e903421fca3a3c3bd1aa50ea612e865d086e14fc2988023003a005401080eb202a3f8c31d808f0bf20d7c1b68309024a0ea44138815103219f43a34855803a005404581049087008c00e81471086308c64a4843804600740a3825d0872308c68d45cb877a0eec2e58ac28fd7437c5f6465d8a7e14c4011801d0a3a140c07081470cba17c409f88391846349a09fc5390a861a1c1b79015075a0e3c09f465d904609745b6853f0a620efc1dd85dd085617cc05987eb108638da09fc841003a14e4762802101d609741de8e4d1c2e34a465d813f1b7d18b684a80008c433a3482844dd89ba110c08f865c875314c42a1866f1b1d0976409862d0752097440e86210dae0ef4011801d10aa138440c880b086e0f7461181471a21215629885430cda429471d462d8752097440e86210dae14fc29c837116c11886403825d103a2db43168a0917de097440e853f0a723f4c31047ed803a071473c834706b200bc11e462d8c5a06b43f4462d84ba038440e425d8bfa18b412e87e91ab61fb40d990928fdb201c29f85390c4221541c9825d0c5a0ea429f85311db21fb43178f8b0bf11fb6010801501720eec77687ed101d215612e862d0bfa3bea12ec62d1b3e36d42fe853f0a720054010899f100e215477581810726188442680db0986040c08280bf06de097242ac5fd0c5a367c6da899f100e14fc29c801500420f8c1c687f30c422d8c06d8103020a215405f4d9f8c5a17f46ad8d9f133e201a6cfc3a90da6359c7ba8eea9b0706a40c74bcf979e0b4262bcdcd1b820fd46e24b6b86da315a5b0cfe30c412d3e6cf82051b052d3627986c8933f0e040d883e28c5b0ea45fe862d09e617f41df83bb104e13641f1850f06661e2c73086b50d6e16f455890a48a97152c01c82111d4518b61d4899f0c5e18b46fc880a933f0efc1dd8429085a267c0598eec933f12d429f85391d621884775885781b6267a426c0db033920ee29f85310be6138c71988399072215c41d85c5109921561b78b6104b920ae001862b16d51fb66a690971ac11fae3f58539004600742a186870fda051c33e8139169a34a45a7887b0db11fbe41587ef10aa06845d948418cfe2102715c02f047d37e61de83bb1bf238241fa8e2a84bb2cac12e86449e2700bc1ac8347047d3bee77d8d5b07c60e343f94efb8fd206a43f94eed835e1fa272fd0a11cbe3e3a6a8c3bd077635346a983f51abd309e1dd8c271aa13a9e1de83bb1d4e3c3c1fa8ecf87fa3192753c3bd077637ac0dd8dfe895312a450b474d8e9a0e826fdc0a1190137667f9878a9b871e242884db589b2135c426482989e213d44144da99d3e127c3ea4d8f87760f046c0c4e708e135de17c808e9ab7135c4074d59a0861aa21e3c3770bca0f1a698c37720052ff62758bfc9a2b14c42a1866f0ce633ee27486d30bca41824e3c5e5138d33be1c98ce38db20eb2664c6d30ecd323e7368f8e985b0e046164c5786523762291c67d0a4530b61b08f851f0d2a8e18e8aa2980336041018c5695a70efc1dd85ef01663a9a3ffc2a306520e3c180444f95a630042278023002a049c671444f985a14fc29883bb102a1fec2278165023e370c3ff8c8f100e06c440e84e509c6209c2fc880f0b8e) (ReplayFast.packedGroup 6 0x8440538c110ae218a404380350f72152c3d284151d5e3b442fc83370396158c2248a99182900d601780010422029c608808717ae43342018ac500d600d45548528806b00bc000855900721abc35686ab0e423b4c01a8c150ac619b42fc84490795021e314802f000208445eb803906b20d1c113823d0ede1c7c76887370f4a1ee48668403158a00ec0358417010e2ea4076824d0529029e5eb802f00021abc355862f08522b1420180a7044e17dc74e8d33082a092460a87850ea2187c1288420814f100c317802f000200e435786ab014e1dbc20a871b0a9217c430f82490ac609442a8cc1508431a442104429885200bc1ac84cd068e12ec355842b1f1110a621480f30d3d10a6032869e882f005401d8355099206fc3c180690fa23dbc08b903687672f5c6068417076615cc2bb8421983228fc5d4441780be30221d9c4bb099a10a40178359068e08fc1d990cd08060004562821100d6108420b85299f622baa210c24713b10ece017800100c718ac2a880390456421202fc015183a00bc35783590d5a0d1c02f81bf0b1215142d48baf1eda157c318823f00c62f5c00a84bb099a10a435686af037e15142a38a3f181a305460c8643182200bc00081b5076616bc2bc86e50f561c6c3aa8ae715d6083c7a98ac486b708b456f4063802a017c2c48c1d0b520d64318834f04ce421c0348f7d0212130c0cf802f068e2ebc11f86ad0d5e06fc2a2855f1eda28fc031810506b609ba031c359069e099c261856d084230140318543041e1a5c5664063932e279412e8a0a80bf30743578359069e018c02f85871f2a18c4785405fa1b60d541a78729060e161c0178359068e3e8c5d78f6d0b4e2bfc11f85470a722e545bb8b9117322cdc5bf8b97049a15f42d7805f076614a229cc355069e0c1c5d481fb0a7217141718c188b8b07ec5a485cb168914e64f089d3049a1afa031cc1d0c6a14e42d486230c6218cc377808d01da150c2e28c111752018c341822b18191bbe01786ef0e8e2ddc1018ab48e8f07ec1078ab88ddf00bc1ac8347047e0d3c1318ac50dde279450589d70c1e1afa377d0df07d2437229ccc1d0a7219d431a46b78d6e183c3018a688d6f29843028a9a8ceb00bc1ac8347069e16a4318863304c608fc5d486750d6e1afc12689e513ce0f744f446bf805e2e541158c2a8d6f00bc5874675805e19740fd8b8b172a2e6423a824d145d19764ed89d707ba277231acba5005e2e0c1ac8347069e16a4318863303f6098c5fc823f17ea172e126822b139d17160fd8ba88a8700bc00045398d5a16143434531805e1ab41a386ab06aa15745e78f2a8a4f00541ca821d05461ea459a818521663bd401288811ebd1316108822915a9113e00a80ab20f9110e2218ceb188e05446614443997e30d40a78c3c886b0c7c19289f087831e8447043bd802a159c5204055802a01540e243bb802219d210cc21918a2080c69c421984320814622433d834a230a12ecb7d1cb21afa070c3611c41032e7748ffe803b19f427c844309aa14243c487d70eea1b2c364847f067610d200ac01d100e005414587f6802b00543f440bb81b60e6475e405986c23dca011c3991fa100860458106802b202c29c8531002a168c6a88021103a007402c80150a7214c42d18df9003a1b6a010c0150a0a202c011801d0dbe309a00ac80b002a20740118a111aa100565b680151016149c01085cb10f500861de83bb0fd5005600a80210176032c5fe9021017d032e00e85310a8603845f785030a3a1384336844f1c7502ee293810680b3212c5f74023990a007600e80cb103a13cc05d401d8046007402c80cb04ba3d2c06d875a817702ec065833d1039008e05d80cb103a008c414850f0f121f5c1e080590fe61ed426287fc8177007402c80cb103a136426b880f15a6209a011c023003a0164065881d09e618d45698d5b0a1e1e243eb85c504ba14e429885a5017620fc41e882d0c0616746b945c58f6a171231ac0cb00b23e4c01186d88bbb0e3426d85c7892641ba2e2cb7d109d0efe1c783be803b032c40e8eed003a032c40e83c10d2a1e243eb87fd0af713cc3da43c18046208a00ec02300b20dbc065825d0a7200741c8821d010a0f040c08fa5075a0e9c36c86ab05e10f0612e8059164e3d2a1d1c38b218502161c88e9880470e8c00e8023002a0f040428e55019620742bd84f321561fa4287878b1cc22fc44188e9f105d0e8e01183a28783008c2bd80cb07822072254cc1b20810f068558eed093e41d44004023819620742bd8023078213cc24f90ab0a1a1e24065881d0fae410472a88008783032c40e857b1dd6209c26c84f301760cf619e87e10ec214fa011c0cb103a15ec0118015024a016468a85c7093e17147758393078212a440543c1903a13cc7758023002a049424f83bb078211c425a884d18360cf22e3c3bb0782134c238908c8b8b032c40e84f300b2097428687890fae17143f9881316fa1ff406d8f4a8b8b032c40e84f30a1a1e243eb805904ba0e348368e6701863d2c3fe860f102515ee02c825d0bca1b4c31d453f893e1422213c6030ec90efe1948f3a875319f472243a381963bb440e40bb8726097429c80db04ce2934132834301750cf64098b7d0ff9016602c880a81cb19f471a405980b2149c19e8ea680b3097402c8a110c7101662de80031016)) (q (ReplayFast.packedGroup 6 0xc46185854080af015c188463786de0eaa2f4c4eb0bd10c3628090b6842f0d2c10b42b3883e0aca0aac30d02a9173601d85cc8c6b2fdc58a4619872a361a309c3671fe917c618a8fda8ba700bc31b443d89ee10f2162c02f05890e161c28ba0842f0d6410b45d1871e11322e5c6291405171626c88f48b871d3428645c186ee17bc74345958dae3e4a2c0c0b3170115f63558fdc8adb27542b6457783f608446dd457586ee271a2b6cc97049a32722b4c67d192515461ca83068a9b140c0cd431986ca0c646478e9e8a973ab43b945458b6a13847ea454389ea3bf229dc4d9171914e624f90748a63125c34086a48a5335ec6c28e668a333984831451389ea127c27dc4d90a19133624b818c899313cc36644c589320b7a0dfc49f0a4906f626c90ac8037115c20e4013837a004c00d808a837b1fd40de81bf0c59112e2258c008977036c13044899afa08146cd444b841e07ec62d414d829a059c0b88173186905360a68c5f02ca30e20a6c14d02c63342224c4e30dd110a61c089591cda01620c6c4fb02720632212cc3719b20fdc66a44218b0e3d5220dc67f11510836458888f1126170444a41c184ce083413040b984ce07041234017802e003405c44178726417a204c3dd1c1d0f6e1cc879087a308941e843d58272124c56b43cb8732036c0cb43bd95ca1c44289401d891200721d9d091061e1c721adc21d06b50e7e10e8ebd06b7098474183bd04790d5623e8408831b068c1bf8c0303190d3e19283650346397a19bc381086508e609c8612846b08d411c835c8623080c3e2430f812a010c00a42e180e20faa16fc4d50a190b46271851c856b011c21283d50ad20bfa159c5b70563025c1ec4015802a398a14ac0151d0909f600a8b0484a300547fb4143802a050a123c015163508a600a8afa842f00545924215802a106a106c015148107d600a904c8397005445d41b7802a17420d5c01520ed051600a9036821b0054086413f802a3ce2043c0150cbd01ae00a8544804b005401240638a6a0f62005c6d904f90026004806b0016018c043813f1f6e04fc1a7835506021a34865413f86aa2f8c2cc86991ef20d3c22583010d161d3a053c4d909e604fa043c00900d6018c10b88e680c73df403180a700d2018c043800900d60d3c1aa802d035601a40fa8f6f089600ec1ac8347005e08f42cc84cd09761aac21587630f46072c315872680c701ac031814483571abc2ba414580d63df45f1408780d63df40438be3010e3df4053c06b0b3200240178ac9183a433c3118347069e0e9c502832516f62eec5ac8abb035a1e1a043cc1d001201ac1a3834f00c60e9c347808d1fa6091a031c5991efa1a640208b8680bf01041e9402d9b2a0c140f8400b801601ac00486ad0f7a1602005c06b00be00b40358009005e017c3558c1d068e0d3c1aa8581179a018c0058c2e80c71d4c1688f5c8017188c00586a31809002e2c0802f17822dec55d8b9f176e15340b4857700ae002c031824917921864327405f80d600240178347069e0d5410b814503564204168805f16d22d4c5ab8b5916323aec158830305c22dba02fc00900d606ac840834f068e0e9c10b80a700be0e7c5df405f805e0d541a382d1069e12ec35584c913f627c4181808700bd029e1a3802f06aa0024168834f074e06dc05389f0836f0c445df41ab869e0d1c1d3821709860d54180819b16c606ac5df8ba905be2d020d5c4c3097627ec4c981ab0a3228020a2c34f001201ac10b84c306aa05148408301217a27f45998b5705be2d620a2c009005e0d1c1aa82d113e6029e02f86ad09761aac264866f0bf615a423540878bf63d74235406b9812002460e802f0d5a1aac03580871e56433c31980a7028a00045df82b3182905160178359068e08fc0a289d0814f00bc0538abb041a2ad2053c02f041e08545bd4087802a00bc35786ad068e0d54169908b0a62021c7bd85450b1216148648675036e2b02043c53b0b4d01ae6048009183a00bc1a3834f06aa0e9c03582d30a621922035cc1d00123024035834f068e0e9c0178359010e2d7c319823f1ede00ec0e588f8810f30741a78009068e0e9c5af80a70b0a162404340a7983a00241a78347074e2d7c356835516761a245818086814b0c3c6f3408786b20d3c31882630c6600bc1a3823f0a72150a035c6ad0d560abc795805f007a3e442d6805f805e017c5bd8b97056a2c7202fcb2f05660adc59140359376170c4de4033867a2422016cac5080a3012004c05f183a1abc3558035010e00b4020806b0aca108c3cf85f3082a18bc5c38aeb005e304400080a718122ea4554871f0e0a1c6c30f822900661f1400480a4848f0cd45b140a7842207ec5d6406b806a00b4053854300d601a45d481fb06b20d3c0328261010e05144e7865d04962c22053c0350e0e00b601a808700be00bc01680a7000230245f1821113ad029e0178145084600041148aea805b307402f8035014e00b40a2c247181900b61ed802f181200045628211005a05143b741cb805e072c1ad8b90839708ac1148af2828b1c6c30f8145175206fc2ca85690aa1051602b872a814f021c01786af0d5a1aac2b284230be617e4311862f0ba630240008ac515d630445d480f7049a1312043c02f06b20d1c11e8423028900d602f8c090766307401786af0d5600045eb80390ab2) (ReplayFast.packedGroup 6 0x3a7c487468d9d4a1a3411f48959ad2081469b45db8d5a176c7894893967a03e20b6c21d06de4064752416b82d630cc623816d189d142e28589b2911f14ac6c446278c4e388c3148e2c8c4f189c3158e248e47060c39148299f8a08222b3c2430ace08f2285c0c91399126608f84991052142a43dc40507fe319242ac3731ced214e139885e879b19ac1e6429589d60a522e1c3810b85214678882fe909f13644ab484d89aa253a425c3cf016a10b2424c28b04f2237a377c5050ddd11be10e846e908f0cac4208d48908b01043cf40cf819e21b2420c325062a2102421c32b1a91210618f8a6e907f0c544fd45ed85460c1a2edc5ed0bb601aa41ec38100b106ee78781bb1d9e37aa395c3990e550f361e68f4e907717947414839855215f241bc34b17ee04fa41ac59d11811fd60fa8f128e830c543a047a7834a21e21d5c83307061fdc1b887f50bca0f1c61087a71d060eac4e185748f4f20d443788d51236420c3d348358fee20cc7c947f590661fdc80a850510660e0c175881d0fe920ce43787f707061b4c3fe48319dd21a52417cee90af520b617887af0396098a414cee70e6d209e5b38788904b127c5504823893e3572410c2a30aa307b42a8453b8a760982403c0bd100e320240ec4d712d1206e2f585d900d5206633f8a7a902f19fc54447fd8ffa260a40ac72d1235204e33f89fe895313cc25446c78a5e1b1a408c0171e790ed61da8fac8dd71bac3a1480f8cfe28d2406c68b21063592405c59d063a1aa2404c91b1282078447747f58fea260a403c9690142241a3fac9810746246a1c1c38313091ebe3568ede87070e0c3fa886e876b1ebc1da48058fae1cb65be8972876b0ed43964743876a1d0a3ccc3b50f311cee1da873a8dcb0ed437246eb876a1baa3fdc67f15050e0e1c189508fdb0dbc2f3821d0c7618fc11f86151e491c4e2cd86a689ff0e441b7821d1f3a19121c1c7ed100a1b5c43783830f7a23540d0897309fe0e3457287130e3239843f086cd0bfa18ec2de85e7120e0dac3598afd0cae25045b5892e87071fb440286d710de25a43fd88d503420e344b980c70ea2103420c891b0706241c1c885fd06de18dc10e8ba71e963ad40378ea101c63a0c11e800f0bc2174c0ed47fb8dae0e4c7c587fa900b260c3fe886e90033bf44a047fd851e23ba3fdc9730832241a05cc3990302179c1b9821d145a3bc457a8f13016a072c59a80b88fdb1fb43fbc86f12a21fd614588ee8fdf1a5c54347ed8fda26023a8c7511fc91fb63f7898510de06bc26c84f3093e1fb483a877b12811fce253909e8d130c7c34447ef930a1fbc43747ed89b23ae43f647ef923613640d787ee8fe30da445947ef8e0a25ca3f6ce9f125d1fae24f84d90eb51fa682e81f100e629322e3c1f50b8d0ae615c86ca8fa3030c59547158e2a3bf23e2c4a31ae11ef627184368a77044c29d47b9864a170a3d1c4d90f4514ee039814a89f7180c84943a18e921e243e683a109f61a8429d47a39d724142024c1d51f9601223d0c7890ded1e1e36a90148d2f1a2c34b47858596394a3bdc3291bb91a4e229819c876f1a4c35a43b5876e0ed424888168eb7376428647538bae39923a8c6f30fbe2df21c2c3850e7e1e1a393c4f120d10ed61da881688a7035c06980248773035c83943b5876e1d4c40283b507721ca475587dd08a5152e26c854b1d3d121633e87a088a7135c26c880d104a04bc410867d1d1620421dbc3b7103510f608f845287730ee419d8750876f0edc40488170fe20e343ad43b78f0a1c9c38e9091018604c440b84850ef61bcc40b8809076e10f440847a1863e1a923c3c7dd0bbd1c9e27c881687730ee41da83b709f21c9a3c2c7851009146e27286d50a351e1640483810eb6205a229c65b08a51e0e33481f68eef138c7a2476f85ae0fac295800d04b51d6e24a87508eab1394368851a8d3f0b7434f475387021d4234fc68b0d3d1d461dc83b50cfa407c27c8c0e8e9f0e2c1c1474d8dae3e2a242c3b9076a19f4242474786ca3e3a393c6e30eee1c9a39bc07d063605ea22ac36d1e59114e22984ad08a912265c98488846708cc162472b848e067a2e3c21d06820aa411f8e83008a00920c5c0c70352171c0c540c98e0a12bc0644729895a12ac393c67d08fd1c8669e8d4507ea34fa38fc4e505fd1c46281814303351c1e1c083650a4a13641d0869b0d423fa484d47058716183c1f146ef8dc2359a374c6751edd11e623c84751a091afe06d82648ac7341468684751a110e7e2b185b700d5004e009839e8cbf004c32f430f80260c3a1d9c0130765149e0098526889f004c22740158026005214ac0130529094600982508287004c0a142478026091a0fac01303e9072e00981ca836f004c0db41ab802606aa0a2c01302890436009810c810f004c043406b802601aa012c013004919960d286648d47117c252469f8d02359234cc5031ecd1a5e33f8d648d2319f46d143e587ca1f343eb904a88df0e642be40498df60124237468f86ca0292346c0451e811a2626c86570f863a7a341c2cb1df119d6008800d029519b601f8b868cbf060c0a290b28cbb39cc216464f9182068c472454f8a9e00021cfc395043a09840f586ab06ee0e7c0a281831eb50e7e1bb86ab072a08748598edf073d192627c90b4846b00bc11a454189e6412201bc03710a5))))) (q (q (q (ReplayFast.packedGroup 6 0x120208fc251092613bc0db811f09ae1b8c4aa85090f121e2c3eb876906762532371c49309de135c37187710a121e243c587d70ed217543eac33b12791dc627784d7128a306c2ea46e389de060426b87d50a121e243c587d70ed215ec19d891710ae0f2c26184ff0ee2240a19dc40d0c063a2c749843b08f60cec37147d5872613bc0c084d712ee2784284891f0f12215c1e587d7098613fc505898b06e20e9c17a87650bfa1afa3b8c28311d50be617c8bc484a325440db811f09ae0944254894084a3260c0c0825110ae0f2c26184ff120e1d2e14188ee8d130e4c10e8726836f047c27984d70d12124c1ea85090f121f5c3b488d911a23a2c7498603081a06da392c4f30926135c1ea85090f121da43eb88d111b210347458e930c060cec6cc843a8d13152c4c188d509ae2b744b9454b834a23520f5c67d0d11047e2a584f3023e2544249903909ae19f439289130732036c28486c90f1217f40f58a168e4b124c26b87248a97152c08f472781b6310c1e5454b834a152c76c872709261d2c06d8aa107961dc400f8a128ee319f426b87710bfa1b223b8c3cb00461afc1a182f51e691d2e2498ed9034a135c46d867d0d121cb64638e5513fd1c9e46a89851542127c4b98727120d152e26b82510a963dd424984ef09ae1d2c3968e5518361dc23d0c1e1171d1dc62ea8bdf12211d2e27784d70fa91cb627784d711621c9660d8bde8a9706944628bdf0fb61f74730873f0a96231c74f831111b61744464454b834a19f472a88c902760c54173c29903c232d2128c4d71236127c2798c1b0e5907ae3b487d701b60e6426b8ebd129a17f420686cd169a06de21d833b08f61c9208fc74b09ae047c279849f12a22054286867d20ea0e6406d87890f161e3449b87d71cc21bc43b285fd1d7a008c35f89e506a20d0c0f681eb11ca0c9c80686a50b32193431c81b704a22c2c17a8f27033e12fc209425191ca23f449290571f91047e26b811f10ae3dd455084ed07962a6c249850d0f121f5c33e87651aca17f47cc86be823f13cc07684d70a96047c24983d50a1a230c3c58e6120a228f208fc4f30722188c26b88d5120e0b9c57e838d093e26144a083e320da14341b886d30bfa030c3c5878d16d60994133873d0ee21c3c378892f03da089408f825112f5152e1c884d7043a1e8424983d520ea23243bd8ed9118e152c46d47a18f42235255ccaf503952ad63458bc495430f2c42b84c301b60e640c08b2b1d7a13fc03986151f491e8e4a387a311f52a6e4c2890709e61e8a541c3d5215120564a888cb07ab0e341ea474b89ae1d2c24f88151eea2a6a40ac49f09e614343c487d7102a2ecc5ef88c4902b13cc28687890fae20523a5c74b0d16135c24f84f320ea14343c487d7178a293c5be8a829537254438389128e97135c279849f0a1a1e243c587d71cc21d2c4a88bdf12251d2e72a88b117be1cb2383c67d1e010ede1c483d487430d941c084f30a4a1c1c1d0874b0fae39841db909a953306c42224a9586c62402544ce610ead28de1118a128a3314643c5493b895224ea519c6f120191e5e5198797146d2a1e0508c7c8fff115412a87fe94f712a44314a77828a1552537c4f307020af2534c5051f7529861ca8f2c937707b419642ab90c6028447d417b937621720bbc0d501b2009209ac02f0555047e18f811f02f604d40bb4323865e0c8c6a44a4186c6230a51fc3311a9210d6193843493632cd44d885bd0bd6000c5748af5028a03640e04a3d9db2236a3d0cfbd0f410b9e24f84d70a2619943c4878b1cc2414483188fb11f20ca41734a359f7a407250bd0791427040c082803b017d159e10e8b132166159c017882c9423217443a872710d5282e4bb8727121528260d288ce8f4f06bc3d34a05834a2312501c1af10bd090e3698371078e179412189c3047d127624e85088d9313cc60d86c893ff12a4464449990ba2374482849911f127ee1a5844c8ebb1d743a149cf921a398483188f8937741a443a424f8bc22bc20d4c1a9049e093465046b58d6a20f61b488c685a70b4c2de800304690ef630189ac835336cc1258cb082d706a41de414d829a05aa388c4f1217d11561c7845489bb0e5c388448d891a1372289c1a50a2520ee0d8883c834f069c55f455586ee20ea079c06501e500de2aa8036917f03b44e747b98c8a08741c890b306de26ea3d6cf1315b114c618a853087ab06941ea452786e6149a2b9c62b117d10f61bb85e505fd0f1626c8365057b127c3dc417b86ce0c7c32d811f087a1a9435482bd02f6416c01c83c5078615cc3d649f3843e08841ec4445893e0c9422249f190622df24f2c9571dee23f24f0c4d70716183c60d86cc8953127c25449dd8c0a2a524edc66908e10aae10e82aa93b30b146ee41c3838630a22e3c0030b8e42ca4ebc6fd1c8127568578000913334dc1018c4e8d772b7444c461b83f2186c11f45db843a07b42ed82f0827f04fc11e468d871e1eba155c1eb055601541ae457f9e962cac176857e8c2f08741b7868c8bb31aec2ec8fc68aff0e4410e857d0afe185436c457f872208741b7857f06ba185c3178f1293a7179c7a849cf800603c42e3c5bd20750aae15581ed0b8d271e0f58b2a93770b1411e42db896a0b6a4cfc351022e04fa4c9c32d074d22ee3148d629167418c47a446b808200f423548b19242) (q (ReplayFast.packedGroup 6 0x1b7c6128a3e916727cc268477192a61c9445985e506ee24c44c084f9092e19f43b890130c9a39bc4be48b394e61b7c4598a9714b6181430e83311bc922ce4c3827b123922c600980d914ee197c2574591859616421d7c5ef016608240fb8e5b075e041a428c52b1d2a2bfa26bc4e909ad090e369808f13f6090a3b8c381130219f424b87708f8b247412e89748ee3407c3ee86f1064a1a92392c72512110cce27c83328e4b1f1439286d320021dc2392c72512a508e61c6867d047120b6274882c90732e1446b482d8bc62096227842e8fab0e5c1dc87d5032d1f163e289868f470c4455241099d1e042435f43df8f4627ac50a83df14311f560a0844f02050c2e18587d4903b0c9c5f3481593723a2a0aac1550d95200624a8fde8feb298c0f08a188fe316745f347ef892e1cea3e2c7c512111f8e57e89428fab0c7c53847c5850623c23d1c6051f3d1dc648e826b11e11da624b88248e9f0dd45494713892a1c4a217c42d085e0f3c2088024899b0c94266473b8cfa3f9c5ef472584fe23c237bc01301862e8c4ba469f92861a7c3f7424582ea1ae412246eb89ca1b5428e46218c42407a30bc1451cfe041a2bfc21d06de06042bf868d0c2e18bc39281f48c2b171c10e839106de159c34688111d6a186430a87f4887f10fc16b416d9e963ad47f6816c8d6b1f8c823468185460b6226bc37709ad198e0f98f108bd70ddc2f5855d05fd175e6f78e19080231b22e7c5a91abd15a61f88f55204d13ee1988a61065d10fe170843e89af39d442844af843a0e5441c443f8b1a3df413243df881a1d3a1d1c3df07c21baa19bc49309e60e1c3428251095a10ca08fc11f066e135c0d8894a866f0e8c155811f066e124c1c984f312da19f44b286031d161b243ee87df095e12b475586f3090210fc09880c3032d135e19b82ab023e25b4249896509a719f42eb8e8a897b13a43348ec28933180c33e86c882c305240b042518baa04ec12841eb892607aa15cc49f0eb50aae08f82b903620aac40e866321120e0424c8bc3152a0c943f18540893306c4616892885570ae40d8811f055625a215cc11f0932134c255881d0cc642244a5849306e2332467d86d3079224a4480864d0cfa0c7c1b386a50f7e1f0447487d70e7a071c15c4499866e0e8c08f84991296395449d449989323dd44a54499892625bc0f5892887470cdc08f8a091766233a19bc11f12d10cce09d86850915099e1b98abc823f047c0d8839d09ae099c07682ab0fed099e08f81b109ae0aac13342a185421cea133c267023e241c13f88ee84cf099c08f81b109ae0ccc24c82ab09ae21bc19b84f30362135c4c186f721260e8c3c485fd1236397405d880111a90cde0d8850517862094841833689330ccc133811f0362135c155849911de0a344c14499867623bc139891a86771aac3d48527097a173a199c11f0666135c0d882aa86670e0427981b1078a2612133c11f0362135c155826685f713ec495426784ce24ba155c4930cfa0cda133c1b109ae0d84537417b8dbe1d9c3e2411f84ce047c0bd85051f5e02f44328a8711f9099e08f817b0fee135c27984930a0a3ebc28687890fae099c6b386dd06ee06042828b730baa24dc33e8bdf0eca0e5c6b285fd1226087417d826284cf135c40a42518d0a41120bdc11f04a205ec13381af092613cc26b85090f121e2c3eb876917be280c76c86b484cf094426b84f3092614343c487d70baa099c05e833b06660aac47d84990512251224cc6d30d1615a2199c33b017a12641998281051223ca199c4d709e6124c28687890ed21f5c199878a89331b4c6fd84d706e21b4c46e84f3092614343c686f10cfa0c9c352864d16d60f2427484988677135c27984930a1a1e243eb878b0ed21ad426b84f3092614343c487d70baa218c42e83710da6216c5b588611ffa3f220bdc11f04ce0944249817b035e28420bdc11f04a2135c27984930a1a1e243eb85d504ce05ec3d1433392160cec481417b84a2099c72a84f30926135c286817b0f1639844e79069050222cc49a42678666094413381af0ee1099e12884f30926135c28487890fae17543b4878b04ce0ccc34081810fe220b43ea8944905b08741b7868d1eb23d2c042861703da206a3f8c251066613cc24984d70a121e243b487d70f161fc41d1833b122d1fc627984930a121e243eb8bdf123d1dc6279849309ae14243c487690fae1ad43c542678666094424984f309ae14243c4878b0fae1da413381af0d6b21cc19d886a84cf0944279849309ae14243c487d70baa0ccc34086b50ee2251c27984d70a121e243eb839304cd1dc626b89450746244235ac33314d2094419986b509e6124c26b85090f121f5c5ef86e3923e0a3c46f46b589e61ad43bd887310ea1fc443046b589ae21cc1d1885e866709442498681072613cc26b85090f121e2c3eb8e610baa1ad40d7844d10c621d472a86e284cf087480f8765066617f405382670b7a185a392c1ed01091b8e83188608d6b094455a868107260dbc1d683a7089a09440c085051caa1ad410e857f0c2e17845b1882c8d6b135c27984930a121e2c73087890fae2f7c458425190de06bc128468182ba094439284d709e60574249850d0f121f5c1ea8a8309ae13cc0ae850d0f1639841c78e55089a236c35a8657118d094643788330756201a0dbc13b0d02) (ReplayFast.packedGroup 6 0x740cf83c707be243c08f891306da0e4c2828ce3072614140df891f11ee0a0c46f43df878e0074371885e878f00741e3890f1eea248472a891109b212a21e3c01d033e244a1dac5371e65007600e83b5126609dc47043b5876a3dd400e892b125e24d430784910cfa136436443b5803a067c49243af87ba37f21c2c1af10c10cce30789dc85d719f440c41018ec21d7c72b850880432df4175401d833e007408f810109e60e4c2828021025e06fc72a812f075e0e141358493025e0ccc5be87e10ec2238c12884ad0a7d0ebe485827711b90cce1c5897711d60c9c2ce8be712e500861b6850519de13cc08f839306da39541d383090666183c5be87dd0fbe3aac3988021075e094e47a826b121900861b68393074e0c2472a838b0042401c05985e704362d44081819b018604c41298809076a08145f343b5a0ca23b21d7cb7d0fba1cfc1c983a7061213cc1d7890711ba1e8447d43af870a124c1da8b7c870b09ac4774333875e23ac49e87dd03c21cfc5c789728203047c282810106ea0b044a78333059a255413888fc866713541c584f317a219344a6860f16fa0f8c3ee8eab12a21fbc0ac90648203255c26c895117be1f843b0894d0202252200ec19f070a007408f812f09e60ccc439849f078d0cce08f812f093e0ccc2798977078f20bc172401d870a141408f82c1093e1fdc1e388ad003a22aa1e3c38b035e0ccc547867d09aa10ca1dac4d918350e16279838309260e145be87e10ec20b921c2c385035e21aa1c2c383092619f41c28f00875f3f5c49e438589b225e2199c1af01910bae2bd897685cb14442848207835e0ab20dfc1f70bde16443f3410189e21272010ce55072602cc2f3884b16a20084080419f833e243c0cf892b036227c20d9c4910e0d067e0d98207023e06fc0d8839d0a0a0b0448c84d514de0d8c47b819f059906fe0d881be85a729fc09081150e15081e10381b2855709ec13988f2840f081c08f424f8cfa205a103c207073a141415586df0ece0bac12742ab85560b4c0cf820685a70aac10385e31cea093e279824e84f3135415e424f849e13541368904849f06c41be82bd07c60d8c3078902840f081c1be81b109e60f14110c27b1315081e1ce85050dba081c15583730bce4304803863f04423e6a103c26d040e2432010c0190041067e2f282e5178602cc777824f07ad0406229810117a6067a0d9c27910be06cc80883ab03660b4c7ff430b89aa29ba0dfc1bf12410c0626c893484f309e41ce87f7092221ac156867d0c1e1b22169c7890fae1502166c4eb0bde1d3a160c3750cd23c0c3b342a58ee63e043c4429f8dba37a2125c5af0769090e05985e70cba160210fc6570d4a1efc3e087751cc2362a0f8c3892035073e304860d0f31070e635816790f6175a014c06d1dba00a2039cc6d20d60fe4633404d801e3bfa009c72500260ebc392801305d61b7c016c3770bde07dc2c0900706a20d2c777804d0d0639cc1698f6a80271c941bb86ab0386004c0c0802d043a008c06d839908de2bd41ad8261166a02bc0a2858f00e6206c3958663096a4272016c0130302070c3928377005a0e4c7ba83a70c3a3954184821f153e073c3f481670cd239d42e982d906a20a9411e80af08a61a2c33f87711b7a092c65c41678fd22a7c30e8243199a34ec0b384a31b6d073e3928377005a004c1c983a70612070c72a8f7503021aac16082c9039e39d40908123046e114c07f81e51499073e54f821f0c3a301c0f882431afe073c10885a91b71073e54f8a1f039e288a121ca9f043e1fd41c384fd0d9a1f74378824314da29944f5859d0cfe126c353424383c2092c1ef8a26843f294454582771401073e199877d197900b6392801303860ddc35581ef005a1d9c14f85e5078e34c40e782e5157a087c12182cc85cb02bc57142cd843e0e5c25a84b70286267c06b819e84870e5c7c68209015e050c121429f83de1552016c1ef0e4a070c36f8bc3005a073e19789430d1619fc25187691bbd00b6009818103861c941bb86ab05460e5c55e8b3f043e00b40d5829f039e1a0c0a18f3b0b260c0214fc1c300260e5c392818106ee0a8c59f802d035619843558abd043e179410480af02860a7c2f687790f9e18e214fc5890b1e18e2121c2a3059a049c79d82e5060100b63558377157a087c1cb82a31786179421e84b7096a090c0e78143033e035c4cf82c9005a0c02121c2091fe202bc060819a8027070c39283770d56004c121821d1bba0e444d8424380261c94121898711e209dc48e401391ae004c61287e28027070c39280131caa0a7a169c3770cd20b4c73a42e580323652009c6ab00261ea406c865e853f30943e288d683871c940e185751db20a7c10e81810046036c23783cb1d2e004c798429f92621bdc0e185750e4a3b64185894312d60a7c1c3867f0f460e144e58e9317461f74061873f05ca2caa37bc1c30aea3b644b58725130e235c1c686f68aeb24c42ba8943062226022bac72503860e3c2ba86d31f151dc653389eb14da298c33e84970b3a20522bac72503860ddc1c783a7061215564c3891d11e2277c4c041c38e4a1dc442388b11286070c61288391261070e2aa8575008a22c410e818101b60e640e1846e908f1dc4539893b06561b7c4a18965184a211a4b2c725043a008c74b8e91176924ee392801301b6))) (q (q (ReplayFast.packedGroup 6 0xabc0d9821d0a0a029c36c901501560eac5b98133956a2dc453040ab8156141415781b30126047c05386d9202a0dcc10e80b3216608f40178a6109f63524192849f109e199449b40ab8a0a0abc0d980050126047c05386d9202a0dcc10e80ab075613bc5b98b7114c214dc1be8381078902ae15781b3000a024c80a8373043a02cc859823d005e298419140a7843a0b340fb85ef0f0a3772049c11f093e029c05581330a4a2bf415781b3126e0e5447e82af012606ca055c0a715fa05fc053838d026602ac15781b30a0a06740dc82c1205a11120dcc4d5071a24141b18444833b2bf41c684f520da328c15e80c30bfa40b41b183d10bc623ec13281ed052905fe099850502fe0b044ab417f814e0e3409980ab055e06cc4ab884d0bc62b5c6518433026217f433b83d1126e208414a40a7814e04cc00285251195029e099800502fe141416089c5077e029a0bfc26f1196029e1c084f314820af2049c4d909ea14343c487d70bbe19e43c58e610cca0dac85680a70ca616fc0494133893e395415781b3072206740ec84f509b214343c487d70bbe399c3c58e610cca19e449e88fb0c120dac0de865301271f5c72e817f071a3ef47548e670bbe086c099857903720a8404941d99caa067426c80050a7223220cece55033a02ac0978afd128d0676055812f000a0efc24f9075087902ae0ce8d668137088c06a84110156026a0e9c105020e036422741ab8586022a0cec505033a395436f419d8d16359455a8813101e0a0c40b4195978e04120bdc577169d048e09181d3182504267608f5481df03cc72740bb8732310c0cb40b9807e221a002c0051acd02de1cc8181043a28b41b98ab90175014e28284a3093e3922002c11f00a614140028e55016d00160298505000a02de16086dc800b014c2738005055e06cc0bd84ef07320604369868b1aca02dc06d80dd01be02e424f8009087e02345b28d5508fa11ec6798195074218d412a840b113217146cb40b98a0a129a05bc17b055e06cc00280b9073206740cb84bf0cea02dc066cf6f020902de00f867509ce13bc2828f1f016e03bc24f82ad0a1a1e243eb80cd094e11743b540c181b606ac36e402b9efa085c13240059ace047c28286df055e06cc0c0850517ca00ac06087ff073200142738a7f048e048c1e7819b097e276c36c40cd8baa2212002c17b093e141425182af0366030406f802b0d1633cc6b2847d1aaa3df40028421112a34dc6b68d6905c6172a060ca4d00570abc0d980cd06da0abc0d983990a0a00ac1ad8e550db219d41ba80c10cd239d482a82d903ca0412060c2af03660e6472a83750cea1c9c6ee8109076e1414251849f0182355481a8d691936017422a8af704ae14ac6b681d9087218a46978211143511566b480ed06da0e7412486bf1a6e225474a860b03b218ac16c86e71ad50e861b6827d08aa19d2066c0df032a0e642828e551db6052c02986d909ce1aac33487f31cf5014e28284a3104500ae1b6817b09de0abc0d983990a0a00ac1d0830906522b2c52684bf0db21a2c0988675003e3c7c3348e750f0617a405b90551622127c0e080ef06a20ab416c850d02322ffc3c6402b893e14142518415055e06cc1cc8187030209241d08329149a326c36c8f1f189e2234015821d0bde1eb2015c053003e19d406080b7198a31fc01580910147028c06643a1855e06cc1b68ee486eb0d4429d417b82f63954406417b823e0abc0d987f702f6036c0d581f3074225420d5c3750bc62f44333866103960f4413286390b1206aa1dbc0db07323df435f821784c23a5c74a858d042d05ee0bd86ee86b7036c1cc8181043a0dcc05d80b315ea0d6a173c21d06e627ba110c4bd031600740d990391caa0694464838b203e19f409d83150fba1cfc17341b3897a06cc00e822086fb0cdc4de42219766395419b88c88367088425e818b003a06cc2a0837d076e09cc2e2437d836615041be84ef078a236a0d9c493023e0dd45e8866903660df426d8139076e12b429144db83660df413782a4836706cc1c484db0e321f845ef41b3938213540d94221897a062c00e817b0a82150c1db84d90441150e13d88d88a83213c1db88ca8a6f0cdc4da417b8a0a05ea25ec01d0a9600740c588d504ba25ca254c80710dd127612e897688df09744bc443d9caa26f21f1c0c911a10f7e307860513990e861d08984877f136446d430b820e0b96081806501150b7e0819005020d09be26a88d283e713644c2416b82d6245a0dfc12f023d062e487801d031606fc502811f025e23141378921071e0a8c19488270a2506fe00e818b140a06fc28288c503e61b645b5826e83e7127c08f82e50f0617bc0fb85c10fce07cc1a582cb05be09ba172c2e504de0a8c19484bc85cb127c137838f05460ca416fc4f51232209c16f426f95fa24420dfc7a7118a127c27a82e5071a13d43c48e5d0fae150c3658ea90cee04c41df8910831700740c5811f1226141461281bf07be23120dfc505184a06fc489802d0bc639d447b891906c60c2a0dfc505037e3094489826f07bf13d41bf83c5124109be4d9828d131d06fe08f8505184a06fc3c181f70c9a09bc48f83c7851a237a137c49f14ba295c4f184f305be0c9c2ce8d58837f244c0cfc8f7050e247a0c5c01d131a09bc1d5887709de04e442f818b122d05ee24f817a803b) (ReplayFast.packedGroup 6 0x1d9433e872902f2194432c86010bfe180c24080610eba391a0f9c5050946357209ac31f17361cdc2d040c9893e19f435288830f8d00b610e83950f5e072c10e83950f5e3a640f6813503ea08fa010c0c9004200b400e8133124103260f98021019206fc48b849309a6247a0f9c021123505ae0728916820304043f08764819300b400e80c907020d8454c40c98042244a062ca5d0c062952010c16b004206fc01680c5019206f400e40c5804205ac0df80c5013609c40f9870484e300b400e802102d606fc0de40c589e60ab428787890fae03120b5c02d02d600720dec13312f105ae34a87890f2a1f5c37a8b7d10762532062cb7d10d500b601688c5005a08844638133005a088446384f3005a03144658361062e394430788d0818b0e2c01681bd04de20c4264402d805a177448d402d84ba00b41108413125500b6062825d004225e408f825d025e00b44a6826d120500864188020818b03140b588c4837b06fc46d416b818a0f8c42c413389b213cc15c40c5818a04cc0de892109b205aa0dec0c5070606f426c83d4837b0314237413390be0884062825d11720d5445040c584e203140df81bc818b09c409980c50fee1b4c09784a8818b0e2406282a482670eac0628133075509e61b0827884e309c421e850b04e22314418857a887b13cc138887f10f220c43da443b8e321f8480f42a5855a0a92138c43b123e09c40748917087709c46c18e5d0f121a52138c271113a0ab435d42718266097445b83ab04ba09c44484133855a04ca219c8f90e2224aa1d0c3a111a51046208898a885f1e2c54488f882db08740b64421834a231a209c35511a1104646c83558a32144a0bcc07f02f2166c1aa871288170cb404743e18cfa420a1efc067028d0afe15f88c2832f0fac7db8071032d0f464868935038e23d21d7c4b10875039604d861d067e00741d7868b07a2181c07243d1862224421d7c09b0c3a0cfc00e84930a0a0ee41d78607094e0fac2d48e0d1c7e0f746ba43af8c060c7c33e876511be1f742ce8a3286b717bc777433f803a07ac00e809b023e262c48f88f3063e1fbc32681f704d6242a0ffc11f06b600ca068c0b30bde0ddc74140cb81b61f5204dc0cb013603440028bb3118d034608f81a501a213640eec5050e5a3092068c50504a604bc612409b823e032c00e83b70066036c12484930c4613bc42b83cb0faa026c49584b5098204c433a89230fba0774342873f1d561bc4000832309060c543a08b8f0aae0f8480681ff01a1032e0f580ca84a7069446d40cb8196094c08f833f037e2ecc19b83af11b50cfe0658253067d0e8627784c509aa0e8219fcc2d067d0e8632d8f7708a10cfe4a68505094e252421f83a08197094c19f81bf0196248219fc253037a032e0658bde837b06f44894253823e0694129833f025e236c1e2c311075f036c3ea8946867f06c408f903901b60c443ea893684a70abc08f833f025e090c1298920867f06c44ab81b10926047c27785e32072244c18f87ef17be0c4432d83af0fc224dc4a7833f07722534416860f0282065c0618100877f035c5268067020909be1ef826f13650ef62f284d6876f179c2c082e901663bc21d7c64d0cb60bfc274894e8743123c1d7437d834a23620dbc497036d0dd6273842e8677139c412432389ee2002175ccb511e1094627c8250809311740244167890e059a174c2432011048e335812285cf02bc17342d3830612ba0c5c18b149508861578220859b1aac2ec42c19916000215fc1c711810af68298fc8854319c43868106852b407c483426f87be0ef2116c26f045a2b6a137ca5f1b39086e72e830c841f08441078c6c842f13cc2e141bd837a062a103c7d703b339944b941bd985a246a0d9c8fd036624920dcc4f10a1106ce8048fc911c9067e37f88cc82ff2184616886482c30ab4439886b09221262060c22b1b9d028e55a886e81371754491405d80ba23dc048c27f11bd0176136827311b9014e155819e80670014029811f00ba14140198091034a0efa048c505184a0abc1108cb51db2069414188d880bb00140298207055e0884002809100ba014c28384d9095a12ac2828e550136261412889468137036c1e58669094e04141698bd28123001402984d9012206c44ab409180ba1414160405d800a014c28384d5095a12ac0d8884d1caa25ec128893e80a706cc02990290009014e08f82af044206cc0028505184a036c02987d50d160304253849f03723922029c2af0442141400281b3184a036c1e5809b082a03b4124817f00a6050c01380b1094e127c7db86df196e3244708809100ba028a029c0050a0a06cc27986df00a60b040d881610a7d014e3458053037306c417541618f121e2c3eb8e6102c21e5c51d41b3855e08840dc80cd836639541e580db0cea03320dcc0051caa06bc53d41b3800a0db415782211e6a0c2472a817f196a2324279867f1fae1f74378854b09222d0c353419d8f8642b20bfc1a5000905864ab875712a903160628bb082670e2415240ab911225e2053c28b050a2372049c45705d1001608f809306e60abc0d9821d000a141405390070bce0eac42a8e831ca63c4c05581610dba04ca0b0ca2d043a0e446ee877b166a0b1416582bf0d1608542658413039502ae10e85e71ca60dcc5e8878306760b2c16784a302c1029e08f809306e6)) (q (ReplayFast.packedGroup 6 0x60c1a2839101c6171c859823f016a03cc4e18055042a01b4037807101e21dec0e882c91386000c2de8181024a04b431f86d720f60864018412d955a20ac10c88f2824b132c78281cb0d162c42078d0b3016a000c2de8357068a08fc0c184cb04923d3473981db024a0cfc6c085470782000c58f8b2d155618ac096816881c7038c750800d00de019457681d517ba2e72071c18503020ca4071818103062dd400185bd068a01bc0328aed1586085c37c835501e2000c2de81e30419085e0c0907b0062080c5aa4031830241ec1108031042d0cfe5ee833f001a01521aac6d71fc50cfe5ee873917562b1c1028ab685733d1c0d182b8867b1a2c631433998e2055c68d4337892e0ea2199c34117710c6e4aa841711b2105c4c181390cfa2dac180c1490d163472002c0051f55004e002801285f7001434f400b800a002a17cc00508350bae00286c280f3001403c41ef800a07ba15ec00506f50aee00288a88573001445742ad800a2942154c00514e10a960028a80850f001453e4279800a2a32138c0051301094e00288d6848f00144524231800a29e2114c00513ed0886002899c842f001450041ff800a281a0fac005145107ce002890883d700144af41dd800a25aa0e7c00510e1070e0028a1e837f001447841bd800a25d20dcc005150906ce00288bc8363001453a41338c060f7424a813282f3228c0bc41af99aa336c1fa8cd8834b25540d188d882f3033c673416b92ae068c46d41678b7a1784001802c82c3003c00682e701d505761ee8e02826b0e34301867d026713dc36787dd0fbe3aac37983af08fd047e0028942823b00144c4411b800a261a080c005123903de6a18c4702be33aa072c00512a50386002893081a30aec3a44035806a2692066c0cd13ae1bf46f0869b1c950336326877f0dfa390c3508de28197001458040ad8386059c84785d68137001451c8cfd115d00de01b8a210cae27d201bc6550cb627e2019c005113621f45ec88b4804319bc2f08f10803b2924002c0050362001405684d90042007401980cb019a1084495892f0136124c01b8933085e06e2065c4f309b236a2019c01d07220014282815d0302032c1c28033043a191480a87ad13a6047a00ec4d9000a0694068801d03b903460f5891b20c620143e640cb8d62032a010c0ad000a14148148c25004224940f58950819707ac1c140ad800a06bc05640c586660312056c0ad019621d404d8984819702b40df80ad10ca026c4a840c9890a1efc3e087d70e7a413c36540ad800a02b443a811f04a6008449a80c9078a2612064c979130a00140728252815b02b40b080c902c2047c068803306e23cd419680e10196047a070c005023e034419e803308420dc42758505057a0baa064c0c901c2260c48d827711dd03860b5838b067e0074070831b0fe1038607288ea81930014282837d05d609dc50240ad800a14144328c2500422494056893706222542056c0050a0a309424f83b912a225344a483eb07ba141436f84a71c2100860ff8220800b001401040378796215c26181810201008605680370042026c4974021806e032449a80ad004224cc070892501ee231c0c088570866130c1e5810189fe1a2207bc03701920c0456e892a81c300dc064830105f5032601b80ad023e008406888f9019224cc097892507020d8c54c40c9806e02b401080c9124a0e441b880e1125e0f2c1d3833705f2248a070c037093e231c01b87531255032601b8021015a047c068828711f102b601b892f006e0084495849310c2141449384a7087e01fc1ee808d18d1021e78980ac80c316f40704037893e00dc34b8ab5128100de01b8061010e0322070c0b31d49032608f8021019604cc46d409f87a20002043c037023e00840c38061037a1d4c20882e9076e000409983d080c300dc08f80210192018406588d480c3018408f809f06e217a401084f31b860e3435583951cba1f5c7de86cb0a520d441ab82250cee07b411480871b2503260108037023e032c08f809f025e2ecc46c831f0cfa14443c686f1106a403204fc03701c2047c01080d10365018604f8021006e047c097806101a2241c3a58982813f01842798951070225ec13c895080c300dc08f80211766032c1d04037806e018404f8947066e0e0a030c061013f1364279875a80c300dc030809f121a21d414088f4813f047c27980210756027c0c080ab1656021406185fd020225e2055c36f0bb6191204fc87511b60e34055406181c213cc01b87eb12ad00de03080211db205e40f9806103ea1ff408f841506e213a410b881f12160d9c18f867d0a2225dc3c4878b0f1e1e3406487d70e5e1d1438786f10c9a194432c901f0eca403417f81cf0672182430685bd0f4a1d0c09a8ed3023a046c15b803704620a0407b809f0b420e8c20342178a221e243eb867d051e3a2c47541f580421ec408f417980c206fc0b0c16110dd01860708061023e1fdc288878d0de21e243eb831f1006178c31184150a0a1ac433e84850eca40343288659129a15c430486e50f5617242538d6a80c307d40bc87f701c213cc401806112a905e60bc895109e614343c487d712aa109c4a641f5855a05e443240ad83020e5410e836f1d4a0d7405a80ad0552091c4e3802482f30d8418b821680c314443c4878f0f1a1f5c3ba87450e1e1bc4256831f090a) (ReplayFast.packedGroup 6 0x3cc47441ed813e02141c8905f11ea03cc4c540858c46027c1c8905f004607b417b879d010a081c2c280e30c4d081e311820683db0e4404f83a706861914311905f00461e7413181ed040f1a1c29786c70b4a189a0bdce5511c239540bd8933040e19141e342079caa05ec04f8fd306120c0a0bdc09f1caa1e6c47080f380460bdc04f8e5507221d3436b82070542162c7c1817a813f3954070816904a6395404f80f304860ba40968fc9037d03ce0ee83af01e63fea0b4c09f00460e440b48f71045103ce0118677072208641a182290f9a1f5c079422987963e6425d42198f9a1f5c04f80230cee0e441d3816901e7177c129409f813e07641d7409f837e03cc0294061863e0c9c11440238046004c030811c80470e4482f80610046262c1c8905f00c239543a682a1013d008e030839120be23d41c8905f00c2008c7e9830911b60afc4c2420787220d5436b863b068618f42ad82631376169a0f3c4e5002505a606d816915421f5451b41d98d623eea0b4c39501b6293417a84ba82b706140188a1280c3008c1848e5503ce3f4c10c86d7060a056c0308169118220f46c888d280c31f6c3ee8e610de2076402982070cae3e9c4ac8f0700c2259a103c8e1125a167424d86550d5107663098beb125905a61c68e93125625c447583691b21056e72a80230612079c7e982190dae0c0c0f38e5500460c247e982190dae0c141d283950cae05a446a88ef0b3a0a0c029821d04ae197c10386a9090e16d426181d90c320bc43f080c3174e1c640ad830c840f3f4c46a82070f7d05a624b83d102d223021e8c6570b3a0a0c40580530f8208747308f070b7a3c447a6867d1c950c1649988d9130605a609c8168860724cc47088c7125e0afe1c687f08433079c7e980230612395410c88e1118e0e344978be70b3e249a10cce550046079c80a82a10a3e0e541d68347068a014c7e98219057e140410d425f8782337a10cc2190d62195c6d085fb08b213b412f42698776022a12fc05304360afc34888d48437195c2438309071a403c33e8fc911dd079e0f381310796094c09c8270800b04a42fd8005198d079e01183091caa03840b48270804739541ca81e7011e3cd4322834106860dc418280231fc204c4061805304d2086c129830d0e321f8481f827084371b5c181821b118e097c495421b8c260a0c3e6821b11810c0e46c830d0e321f8481f898284d3047436b898b04d2097c4d08283135109a652282831439097e1348e6483cf079c12b83951e6a0d04181825f020a3ec408143c78506014a12bc3952045079e12b81e6878b381c71483f51bed05e62fd812902f10ee64518ce6876f37046e283f718b90286050805287570eac14681be87570eac07243af802604721d5c013023a188c35886d91f26014c14181be848b1d9c334824507530d9c197415f9a0e31740af8dca80e701cc835840507f637fa1d1c59d03490e860d1895512a2244c4a681391cd10a5614a88ce87132344109c1a31299063634e818c83fb35b4629815f19f105c6327817302e231040ad8c7882e3055c0b88cff03fa084c6818d1f0abe3afa087c10f02e709bc0d180c4821f043c0b981591a41043e6ed815b1a15012e025810f14fe3dfa1c2c46d1ade1c7a1bfc4b71dc10df6192883e86f70cc41b3c3730d010d8616c82a3065d0cfe23c8dc886533de40fb432388ea11dc69143119686193a14ec381053a16740a8429d83462f9c46a42958346252a124c2b712650886229810a843f0d5c459421989722e220a8c955130608640a888d88433046c10f83970a9a08640988381092e407c3be8648843f25141c0813b0cfa407c3ee89611d560c8c4bb421992ee0f744b0421787021ad2106c31f02d1078e115805283b71b643db41d183d604940ea860503a107562cd8d7483a33f4c311861d0b5238920e5c59b0b3a283a0e2c67d0ff506de3db840a82bb011c0834125826642447e989171236049448a413382663f4c1e341339fa6294c52c86230c3a031452a815d02660de40cb41258c46180c30e8fb702b9014e0a581f3024a04b4461850300a623f428d890d212204c418f890702d313e433e8497043d014e09688c303e606dc0b48fd300a505a60db8169121506de1c08125029607cc09688c30a061d5481e890d1202137c74f87cd0fae0a52092c1f3024a121c0a5812d1186140c48388ff09f20c4418f867d11f60e5c0cd8131043e243436a86d111fa242c1c0859b17cd0496243814b024a242c48388ff063e166c0db8be7070223f2092c1f3025a230c2818f670a3a1384482814b055e049448341b7825a230c0f990910262052c4838417063e13e433e821f1219052e48181f3025a230c281814b10ba3f4c47b8b7d0fba3aac47f89070cfa0c8c098813b03360e5c47d4169852221720a9c4e50a39052e0a580a711f9052e47c814b1caa23ea0a5c1f3025a230c47c89070cfa13e438e909100da04c41c385d50fba1cfc75586f10916241427082dd06da06dc2f885310296110414e864d02420b6437d8470826719f4099415186fe10ec850412d920e04e448188ff0cfa40fc3be8322824b243424688f881e70a0c08d40f1892e1212071c52b18a902d668b8dcd02a6336a018c183030200c40bb80d900f60714021814700ab2ab458b8aaf02a22cc2018c34507220e9c00185bd06ae)))) (q (q (ReplayFast.packedGroup 6 0x3343de8ddd00c1022621f80b7028603d406f814b0112010462b414b828603d406f80b7167a11cc01d842d0c66375a0a1c0f501be188c0bd8143076e3b340a5414380661ac40be8645028505ee28184e302f614720bec0b7039e2d7407c417b81ea037c31180b702963b341db817b039e00cc07c86b10dba19145ae417b8da202dc1c181698d1619f46ea414b8732065c62e8b391b8903d61cc879101e9050e00e829e81eb02dc07a87f7087e188c01986b1003a1a2c36e8e1707ba06f207ac43f016e1c740e7812f05f60e0c00e868b037a0f7407a8ca881b706f42538408819b0c9c1be40818102038a039c07301c502de06d81051fa602dc0b486e9079502de1e580b70cea050a05bcfd30756046c06d87d502f602dc157801302fa04740ee8271019a052a0becfd301c905ee7e980e11fa6004c08e8fd3079604c4106827082870f2c7e980130dba07bc0bd8143065e00746f4417b8796036c1cc801f0446098417a8dd682b719ec57c815282ab038461680e482a706ec071412d851e06fa093c3c301c5048e7cb84708213128407140ff870e0552064c31f092e19f427c80c881432184050892881f730dc66a840319b503ce050896681c7038c07988cc81c707ac071896301f6105c4a4886701fe1b44148896081ff07ac28180e302a6258a07dc0e312c607ac0e8869912c1038e071894901f623341c981eb01fe249c4ae810906da0eb472a86d71272239c4b083870fe104261b68e9a81ff038c4a481eb01f623348488131041a257207dc18701e70cd45d9895c81c7038c433828b11cd038e0f580e3066a3f4c48a827311cd038e4ae86b11ce2036627c867d064a085a06ac1a310b103361c08620819703ec63a40bb862606fa052cc25017603840728253014a09fc02940a581ca0c845ac8079039e004c08e836504e6040429380a5023d02ee0728253184a02ec06582af01ca0c84009811d0632352413f8b070dc2090c09640cb855e0cc205dc28b039d02c608f81e10201026e0df8275020100d610e8b29017500ce08e8035006601ae072828b037d0166065809a806700cc08e404980f2073a019c11b00663dd412940358026073a019c11b030e00d41d7804920f600cc28080590576091c17c871480b33b64019812f00b22e1433f818b17b206c202cc2a5055a063c38b86f31fca06e2019ced9030e01e417c8032809309e41d781b3034201e40244035806a004c4ab81a315fa09e2024cb85046100d60358035050e061c15c82bb00f20aa418b8842806b061c01a8049057201ac14382bb057a01e415480590e9239740d381b880d7061c15c8afc8093004c36e803582361b4c08e402b8c8a08740f686d70722417c0118851065a00ac3dc86af02fa3c4a015c391004608740f686d710a21914012905f065a2cd417387b9024e05dc0598215178e310c16380550f5900960118391004a08743228009065a2cd41738177032900967e98023029200ac01a812b03da1b5c1c880b106860e9c01280350b521454011868b04460d641ab80490206284c01d8b8704ca3a540bd8f29083901262d4825904aa1a2c11283511fa6165c0248177065a0a9c091806a80930524345902508c605ea01ac02500463f4c0a480b106a207b40828107087e00d40dd8463008e40940bb40358dae16a2012c1ed0dae3f4c0118025087e03342d4807280570cd44db8cf0804b0dfc27080231fa607b41c880b106860e9c11182250dae417c2358149065a012453f8177004a284c01580690b520f342f98035066a34ac4cb8afd13f900d634581890b721bfc06a80d91b5a38547098d1305c600d206cc32313aa266a06ac68b1c16347c2448e43196627241ee8812819b1a2c19a80f2816303341c88fd3004605240588a7f01a902c6058815b03da1b5c011839110a203644ec81d681b3008c7e9814901620e4482f81ed0dae17dc34580ed073a03640838103021205dc02085a9043103660118fd3029202c41c8905f03da1b5c2fb80ed073a429c614810901fa05dc02385a901fd02c601181ed0d16033436b839120be3f4c06c82a7029229fc07180b1089e05dc161810481c7138408382c303560cec21587cb01c60e7a06cc0cd03da1b5c1c8905f01b2074c16181ab089e0cec5fd87ca81b3008c7e98149019a0e4406ad0250682264a066c0cd07220b0c2d640cd81aa041408380d9089e04847df80d5020e07b40668515020a00c4004845f083e036422783910e460e942318109061e008c7e980ed073a1c2407fc1bb040d033606a810501b2041c227811102420e4427081ed0dae417c011903d09861c8c1d280cd1eae2fec23440cd8d160b6c23385a9019903561c880d50436036416180fe843703542d68106843305ec103c335136e081c67b40d58722008c02190a7017e0354614420799da33a42b98cf4835701040d541ed804606761c881b682f70f841e240f387c2359204fc6570cb625fa042c52f2189008e1c8809f01e61e6c322808502f6417c0118e55054207b40ce8657131507b61da85b0833b014c55188f281e7027c011839105ee03cc3a6879d1d3103ce0298e55013e0a840bd8fd303da067410386d701e60b4428f84ed04362302103c309013e02147e98e55060906760f68309013e02147e98e55060a05ec0f686570612027c01186770dae147c243819d09be) (q (ReplayFast.packedGroup 6 0xe4c226811d01fe01ac053814281ff00740de811f01c2195c27e836901fd050e0de87510201029e7c9857f0c8901ae0de81dd0832014a02cc0ed00b23fb4408889280b303b463d876d20e100b601682810286014a016c8e5050a014c14880dd030205a401687a9014e23ca016c06b0522016401688f3204223d421488e080b301640a1c16901ba050c0168435066235020a1c18100121ea2053c397068e1ab40a1405983c2239405381eb00b209a481088f480b307ac06e8059038607fc0fa821d05220ef408d41eb81da07ac3fb40df8252037a0f5c8e506ca00b406c414382863c4a06ec84904b100b601681ad04b100b60768faf07b603740b483970a06066c07687f7030206b40f588e50502014c810827906e628b40164279835a255c0988255841a24920b4c32f01da1fdc0668168848f09541234275995632b40d78ca683e707cc14081be84df37dc70381ab18e9095e12b8c4918a2069c6254269852223ca12cc91304ea239212bc2571a9e06ac6ab4257836607046a5425585222362123c955051e2652122c00d07ad08c609582e1020908a60c9881c844b158c1128dc708fa377a112c477067d087e37d8d2d168e3aca10dc1930d4d086631185a9029607546ff421786d6014a10aca0d0379029605281be826b06e409a4207829637f209ac14b0269072e0e58193144907f60ea887283ef069c6fa41ef8a3e40f425f84e30f92112435c846d206107ae4aa828f11c9079e0c981d511e50786140805283a7214c42d41d189f219f410b40e38802038a0e0c40301c506ee1ff80e28373125407141b387fa038a0d8c3fb01c506be1fc80e283570fdc07141a787ea038a0cbc3f301c5065620280e28327167c071417d82fa37320b8c1711fd9063e1ac821e80b303b402c413382660eaa0c6cf67002506262af8f16824b04941d5417b8d32004a0bbc0230c2905ce1ca856682c3053c0b28d06815b04ac17e80ac82bf062c79f4121839e1484024407f80fe038a089c1dd083206f2088c18101ab3d0c06a8864821b019c13440d780ce2f4c3c98146818b05dc132404b8242004c025902106ee1aac06b810d018a087426b85bd000613ec0af86b90222151464f81890b55044606b80c5043a135c0af86b9021a1aac1bb85bd000613ec00981210096408408880e3025616a430d8113031210d4390415f821a031410e86ab06ee035c26b85bd000613ec00990210ece10d42d481891a81031600990210c3a0434090816101c616a40b9817b024a166c062410d8026035c36a810d20be1d9c0af417b852a193c0bd83a104ee0a744d540d7894a004c0f38f4501ad062e008801901150316712827b0189062605b821d09f6193c0bd83a31b9905ce45d8d5e82c3004c810815100260e7436a810d20be0c6c0afc38f065904fe0a2813e8243012c00987f906520d6a089c01303ce0ddc17f86d50096044c172803f0489044e11d83a902e9044600985150b7a000c355845b08be0b3415980998132040a087cf7908ca038c09581ae81ef247c24e88d881af004c810851f0daa035c0a8828d118223bc3278bb281af0544472895111960c9c15f40718b3a38fa025c04b00e2004c810818880e301c408240d3876e038a038c0710026012c810843f01d501c6025835b002640840f386ab05c2054c2f585a30a6a01c403680290a06034c0c9810707b239ec0a24071802601c4071804b2042035c20b820b01ee1194212814f02c630fa06bc1e70096054c2f5801300e240842d1853506b61aac06b865f021e140c069819b020e0f641a4814508be409206bc0132042035c087c10f01ef18746b18cf1015309bc09c86b680e301c4054810681d716a40a9407181ee03ac038804b02a6004c81085a8821f18740b9833881ef012c1ad801303ce0ddc3558181082e140c06980d7020e14740a280af09ba03dc08783490326044c17f823b059a044416c832b022f2104221411383ce0ddc35586b9047e15ac08984d10c8e044433982cb019a110a089c4c707b2045c167853c821f0604009857d0226153207bc34b13e639ea025c04b031e118407b404b824204340258104821b004c36a808e8097012c07bc10703ce0ddc05982b48097004c0f38f45021a05840868e75002604843c1866903ce3d1481083770d56041c2de800301522d1c11b814d21320c3c025827d110205dc066861d021e03da086c0130242079c7a283771ce605c40a68435021a057a0b8c0af02e10486090810682e32c4c026412183ce062c0fb8377056a02bc0c78013041604141bf838502e205dc1698121065505c6082818b06ee063c0fb80af03ce004c1bf8385061e0bfc11b823b01523d142de8003041603ac03880132042187408c83090f0215f41cd82f302e207f406286b7031a09ba0c7c1e706ee0bfc2de8003079207dc0098515020e02a415a84570599062e0f383770316118481582b5020d062e0f38377020e02cc15a86690662004c36a851e815b02b4071418981c616a4056417d8c5237420bdc3270c9d059e223847081f7038c07d8ecd0849052e1ee80e2800b0bac0024143843a17840b380dd0381021e2f3808681eb334c6a3816318c1037e2fd83c1006e334a06dc6dd003a1a2c71e408981c6022406d84e3086e0cba06dc43f0d16188c01980b70d620e0c00e80da8197032c6b240898112) (ReplayFast.packedGroup 6 0x16f400c8003037a06ac02481c102e6002432581f9206615942118845035e118422b80f9106613442db85f9014603540cd8007072e268c08b40a381460d9c0bf4007800e066a03bc001042202b414d87351da22aa403b8c86815b02b431481208097012c015854880b700040a9810300b600ec5c340c39c4e07dc70240198b5201240e0801902c205cc004808d0185016e6f78dff1b62016c65640c382a6192c819879f00aa02d622b800f01e5006602480990b7a000c0e080090d46006204cc2b30132416200cc0e702c201240d7805902a605540e08173003217dc0c886b90d7a3b2405a8389034a086404440b58216066c1a483970d1612940b38453007e02e40a48087019a093c6ea4019809600640fa86da8033012c00c80e702c201240d7805902a607040b98009094a02d40728fcd02060ccc0619025026a0d7c1d2816b0712069414a808912b6103427b814b1d8d04d60b8813e81cb16f400182b31f52051200cc0e702c206bc02c815302aa0064006806500d208840818b47214e275432780e51d9206a44f3898f13d204d44f6416184ba3fe4419876f02560bf433e811e81c70b8408540ad8c5237ca024c0e30b52012405640e3809218cc056c0ad01c5053611880e2809307e42b28423108a05340b0804903220e9441485f6809321140b09033037e0764129804882c318cc0b0414d9f8221140a64161832e01ca05ac0b502c2069e66c81a719a906be07f879e81cf18cc2d4405f8b76090402f83d30a56039c03941858372081a071c18501c5065e3b780ac82bb05746ae40bb841202ea0c2c1851bde065c6ff418581c606bc0dd8dea82bf057c0c28e8081e7416426840a181e6196c05042719c4a38740d78e0284d30b04029425d82aa15a2071cded1bfa069c70c400581c6001210fc21f0009035e06b800483df07bc002402b80560012012c0250009096620b800484430884002425386fe0012121c777000908f6375800484671e1c002422d8b2a0012112c7bd0009086e26e8004842b40f4002420f88920012105c3b3000907fe2da800483eb424400241f3841600120f5d05f0009077e38e800483bb10dc00241dba04200120eccf650009042e0858004839f1e6c00241c79e8a00120e1ceb30009070628a8004837f138400241bd8da200120dbc503000906ae36b800483231b54002417d8a3e00120bbc51d000905ce28b800482d31394002415f89c600120aecd53032e35320abcd5d1aa606bc6af41558fca012c4474149886a0cc40be41438b0e3df47aa8264824b04943274093812640c2096ccaf1c46380421c87031c5904860d38e02823f37dc63a81c11c51047607f81528237343c68881a71a2d044e3fb81490d160892080c14f19b903fe020815c819326444d083690cae0322072cf4b15662caa010c32700421b2a071cd77212103860bb86368027195c00940db8592057a068cdf11c46069c700407980f231c2055c0ab18b102ee1168052816302c46f68c65036237aa058c0b101c606ac6fe40b198ce065c63540a5814a37c2055cda7035636aa03cc0791be5029e0538c6718b23b5463840a7835601e402b8daa814b38040d58c6e813734646b0815718dd02264a881a311a9021e1b0833080fb370462e81c11b9901e60d58e0280d7381463981ab1be901860e08c6e80931ae47e140398aa615646f84035800242c401c8c6480670d8c02940238b76335a00ec5870ad1004e0c986a8800b00140198c2500260c240524013806a00cc12981bd0046004c08e801d00a60014072825d0e8e034408040358046004c00280da8067008c05b8101000a039413981be804700140e7802300f205541384023800a3eba00ec1bf000a09fc0724005800a047c05d801d000a047c0de84fd1fae1f7439f81bf01622e3c138401d804600743e687d7000a047c7ec81bc80470014019811d002604b40e7401d8046014c3228309000a047c024801d070e00d41298061205e14043ee87e10e7e1c6414c819103be1f4201ac0b7011200d2024c02303b2014a011c6b10722008c08d861303b60382011c02304a602dc0e78049000a0222011c005023e0c540df801d205e00863ee86f10212086a005cdc1034e3712002c1bf000a174400981cf051e046a002c021023a001403581010046002a035c021023a001408d8277037d00860df80210026008c08e8e55020209c4070831d00d500860e78021037e0a3c04d8ed9023500860e781bf023a0a3c04d81f30236021c010406b8cae1fba002c00500fa014c72a806a80fb001401181011caa03841218b071d3e08543e6400584a6073c09080e1000a14840df807d014e040412e81bc814f0dbc1c783a7174e087451a817305ee0bb458385cd155e02aa002c6b100a6029c029812101c2073c0df81c7000210c42908004814f044c0e7406b81c2089c0df82a11f91018608f813704a501666a98d4d034e357a005c00b039d00c61c8821d06de3d2c75a80311fda3a0c11e82c5202d01260768035806a073c1d8802d00b100d607f8021839e22fc010907b072606fc0ee8049036e01ac0a180a70f7200d46ee876d046618cc1078000809339540534021960e1ac40e788bf0092018417d838f02d20dbc0708c210136195c10e868d146a0084129857f1ba505a60f981ce81ff188c01985d10239029e0e7907b03ba))) (q (q (ReplayFast.packedGroup 6 0xc2a048c46308c20d4c1a2800305aa39cc21a809116f22c841248bca801700041ce8331177a004c0e080090b02026c6e6854f0462002c07f846108c6024c66780c113a1026e31980c100a502660d188c48123188c2d48331086a18ac6e6408f99b6058c6af407d98ba02646264061811e31bc0d88e1b00c2029403e83e919ba058c6b0408f80c2380203ec06118de388c0d98e0080c30bf403e80611c4501f603e82fd1c4501f66378df1032a386c03e84611c5e3fe486b407d87d60b5c295824480df01bc231807d01a204ac04d407d80de118c03e82fd014901f6037803d0c2216646b08d191c020234045818b0026019411087d9025a32bc4e48e3080df35840808d188093020461b803f19b6084400040418382004a00ec04900de04ac0ab8109003a01f402f81bf038e01240958041009637f2020c01d00fa017c0be8049108a010412d812b00de06ac0128e9504e2189c7f5407d821201240958dfd00de012403e80fd01660074211817d04863574025839d035638640378049025609d40768e1b0c561eec6d7866d000208ac5218185148d01f6024801d00820b92010c021128101de19885ed065d01be03780771d1d01be024801d00822e1c64f85a9013a0994048806f0232090c308807d037206144d389ad099a295203ec049003a01045c38c9f0b5202741328109134e246a03aca6b149e296434789ae80df01d42d480910092007464f809d011e01f4308806e813b03f40be8633041d02460d5817c811f012400e8041170e269c64f82430ada06e4044407d803a012464f8041170e0624012826501fa05f410781ef0c66076203ac07500ef18c40be40758b0600740248189193e01d425f8e6b0e1501d600e8049042a327a037c91b030a245a02bc183088e1072024c17d020e08c403980490c4618c402b8c6b003a157c21180ed1c3638743808daf04063c84115867b0001015e083801d01fe08c40398c830166108c02b800100de06c40f18c6e80df078c7004057803a19ec083404f98ce012c6264049846216a4039401d829a16a40a6817d0c660424024801d016101260be81ab0c22057402480bb2016040a024c03b03163dbc1108389030a0222014c34506ae14cc11f90a6804304ec09b88d480270084024801303d60e3c34583e100ad00860be8049002607ac1c7868b03e611941f08d65029e338200cc13b02722322009c02112e600844c2817d0032012401088d5011e0c240f6848712362df43ee87e10de21c640f8813712822dac497801311dd008602481ed037e05dc2768019009e00a44d6838b0cfa00844cc4029809204e40278019005207b403a838f075a0d0447581931a4a1f64183908700de01a408240758d16071402bc019009200a468e404f829608c47044049803208c46b380490711012e044814b071101266b38e0902960222014c1ed005204340824019836e05f40bb81bf0949003e0088616800f00242de804902e607040038019001e1e7c025815501ce000c1f680ad02a5012e0038fb7001e001c78680190f3e03aa015c0ab00f2029c02b8c64801f0064003800f032217dc447836f0b520fb40158ef302a607e42b28423105100ae0038019001e064444783ed0b5217dc113839d01da06bc027802b015e012c01f8ecb00cf01dc00089d500ce37bc1498c88801f0064003800f00ea06bc0aa80e707da016203ac0071f6e003c00c808d1aa631340d985ce809f00640278006801f00640038091001e013e0aa80e707da0472007c0910032001c0078fc11f6e03aa007c091001a00640038049038205cc004809d009e003c03e816501f5003e004804902e60704088800f2066115c079404f8222004406a80b5009e003400881f902a60fb403a87e505de0e5c11a404f809e40cc2b2846108ae134433a85b706f617d205ac423017a08dc0a9807504ce0cc204ec0190b5102660b28c36812300642d48019000e012400484a5077619d404685bd000600f401f81c102aa02dc7b0809908b205440a482a306ce363405c40679b6209347124019803216f400181bd0c6606ac0038049038205cc004809d02a6028c0338091015b02b408a809909a102b606b845307bd024625280ad0b7a000c00483bb0cea00fc04c845906ce02dc029809111ca09ac489409184da0242033c153015a12942de80030012019c04c84590186261432b892e815b1d640f2803d0169019e0a9806700b216f400181310012038c04c80ad09a202d476b40ad82a600fc05640e382d609540d1820d118d02d61cb81410d2502b625285bd000604c40048331086a026422c80ad0702333c11488e0815b09544ab40a38c66006404e808d02a5027602484a50b7a000c0e08173001202d43cf40199f6e001e0518007003218cc04e823102a5027605182310092070400c8173035618cc0de8007014602b404e80e30236053c0d38cda81c701942d6409d8b7a000c004810303320274071876307de0acc2688441052a02240b5838909be10340a584f717d212ca071c4a50012038c03480e481c708ec4ea864e815b08c402c40a3800e006431781bd0c6606ac051805901c6042c4198f7d0ada099409590710159042e00c8633000e028c170805881c7038c02c40a3803218cc0038049038206ac05140ad90f2225c1a7889e81470354085819b0732038c5ed8152800f) (ReplayFast.packedGroup 6 0x307c79e82608067007407c402b804a3b6400c4029803206ac000817c8033004c001808d004a006421f80728033004c001817d011a0094318814301623e842c28589003206dc0ff821500bd006600980250032004c19780cd0225009601281ab004f000c0be402581ba004c432801303a5001600289768037180c00d40218cae3a7c7e780f0803b004c046401984ca0e541318351044639f42a8401380060072008c1f3000e112a007c129002100160128013001e00641128259045a07741c98383037e1edc33e8021000a1a2a010c5fb017a38e464680a11145006600980210fee253406c801903b600ca012c013003623445d98972803723440d0886a8027004c4b88027004a006c243800f129a25e40e781ed0caa0c2448b873b12e5009e012802712f20f944b94027802625c2012c169001e05dc276801b090e00940e7844d03e60c241bc838f0c9a071480740258026076c0bd8389004a0c9401981d112e500964df8a8f04722a42009c00f0025006e0be800f803606ac4b9800f07ca2532007c00f12e100864a681ad10d5003e0d5800f071206dc00081fe801f06f4007802100322a72010c00f06ca03644b9401b837a25e200cc0d906ca25e2008c03704bd003e0d5894c801b00640104007813e24b432a893480071294000c0070002000c046800d05fa3fe408f400d8002000c04681530fb209ba003c0032176001c001867d0fee0e0c12c800b83422352003c003000e002c6b2807f2175002e0008003011a1f647fc8256800f000c0468c4c8003002c00484570002000c046800f035607041e7815f000e313406a821b065e03341f0833c8003000c003800b001e06ac001808d0002044455740018006002c0e08009001a000c231800b011a003c051806103f206ac230800100fa30c4198832f045e0d9c029400d808e0032007c003001e004403f81fc8023003c23185a9011d003e00185a9011a079c636400d88ae06fc268801b114d002e0018007011a31da003c08100fe216a001c041000e002400681030006006c05982310016040c082803b0316035c110808b00d2004c007870315f20994000801119e215b44458139145e296413f89e88023193c044804b111607ec09c8d00801f040c082803b0316035c110800b011601a401580588017040c082803b0316035c1108013004a06ac30e85a90236003c0548e248007003408181050076062c06b8221011601a400380b300260d4c1a6834506ae133c0018261043e16f40008ab12146118400582d9010e06ac2d4861d1e12189c007893319820adc5a5400d800e00340c184cf000601ec2de90a3067601b402a400d800e0024118801301da00341ce8191004a06ac30e85a90052041c18580ff007a00fc077804d03861f2c0fa8393081e34cc7448227027a019a006c011000e0024118800d0b5200a4083830b00ca03fc01e8059004e0544155828d0249009e47285a90092053c01383110096051c6894029808203f400d8152804f255413b8132801b0044003823100260104243818d001a03f4032830b06ea16b407f85bd0c66179c02c87cb0c9a043c01380b700ba255c10b86b30f9a1f4c3eb86f102ca1aa4352819314562df40414027828e193c025814f0326344a006c009000e0104083801b0462001c08380b302b601040c68623002610540a986330e060032008c231002600240038415008206fc008818b088e0c2c26880b302b6015c20f81530b521c0c311818d001b1f64137806102a6000401a8079036a00e4115857904963eb432086430f6601ac376855d1e4619ba003c231004e16a4014805902a6004c003800d1ede046c0ac818b0442003c6e6814f19b60c2c07e808b214e089c06d805a801f072c09c819e801b0034007803b007e09a2013c013000e009c0838103061600fc032800f04d1009e00981ab0052009c0a98059031600ec0458f6f00d20884015c0950c9e012c1028dfe804f018c00981ab0052001c00480410e061f6404882af00560034013803b00860114030807904de000411585790b5e06d401c81cd0e361b94321806b08b2072402a402b8026001c01481ab012201040318703037e1f640c68623090e00ac2b08af90b4e089c2b78589009e062c07e808b1ede03140d48051044201bc0498095001203b403a90d508820804268834d00ee2ef204acdab009634d2049cd630096380a03ac0ed00ea1ccc14b80991aa633c41f38c9880eb187c0f482dd04a201d2027c041001203b40df810500c201e405586251586013c22c845f02ce114a015c2af00261c0c0148007000200e4049810500c200d404a822b039a02fc38d8aa70c3e42e4316802a8127004c00380090082022c2d990a708b21a8c7f84063802606ac01480070126018c048c09116b60cc421a80fd00762e1c0008dc11b9e36946528acf1b89018e0df80930026025c2638029000e010404d800d001e048c0318f6c8137004c04b84c7000e06fc05f809b031e394a04dc0970ac2018c2d340938026001c36086388053004c00380ff061607e400481bf0082115c12d852d00520ac42684091866210d4069400b8082024c04883cf08c6115c2308009061619ec20e80b302ea000c21a8b2117962de400582b7045628c2049c3cf0082115c75b8025001210740af82df020e0efc0454091812200241e78457083a)) (q (ReplayFast.packedGroup 5 0x7400640018002000c00282590012002c00980068017002c001800504b200242fd838f006607d400e82f5001e007473981d71f7214ac1f8815280170024001800504b20e3c01981f50282077c0c0836f074e0bd41778011005e0d7427f8043001500462fd8003003a003e008800e80270c241938014800f17ec009801d000e03d200ac5fb002600741e080df006e30ec0b78cc6801339540014005800a005400488c08027000c00980171caa00aa00bc005004e010400180130322046406480090029004e001820b003a00d2000c0010071003633e8044800700140168002800b00340098005003d004e006803d003100160128005030e003400b802317c200841ca8ccb0bfa006401d80530ef6004a006c0250062001600280250d622ecc01f400592f2003400d800500a600940148233122d006e4b982131765003600680048007006c001402d805a000a022c0cb0005005e00b80f68027004c0b6400b801620da021c013182d01060098832807f004c1c1403d8516000a01dc281000500d607c80028067002c5fb403181d2000a014cbd5000500960d080028047031c0014021802e251200fc01712a9005600b88d8801b0a240014009851e000e0058033047a004c0058023037e21bc00480330062008472a800d03be07d41c9801f0cea18d400a84c700060092010c013006221a401a84df00422182011c01310da005c009887310de07542528031006606e44348bf3024e218c72a8029019e04a40114033802600cc4324039801607fa019c017002600ca01ac01310e900ce439828d10b500c60058003042900a600980cf0026228c2fd812919c9003600990bb001900960df907e8037005c1234019802e23ca005c0130052005c4398025003206dc00d8e37002606dc00b802910e6006400d800b004a070419b8085002606dc00c800b002e21cc00d8025066e125c42d8fb300e100a600c81a1002e06dc362828f11810096005879d0cfa125c014400b802600640db800b10dd00660098019004a0e0c1b88031071e20cc1d64031836e00ae1f0800c804b00940e08d66804b125c6ae4019802600943fb80191765009600b8025036e091a014ce1f038238f2012c013036e216200cc013036e0352006c00d0601005e01280190356005c3f68019035600a40ce8024805300640d58b6b006200ac01483c0805700640d58b6b03c200aa018c01903562dac0148017025e17ec094800719bd00ae00980290032005c09781ab02f1005e0098017006600640d5802900622dac09480cf005617ec1dc4031804a00640d5819c802f004c0128019072206ac05e8017043a18dc11680e10062) (ReplayFast.packedGroup 0 0x1000600143458259007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26124 : (runProg 6 (evenMask 217) (s26124,get4 s26124 0) p26124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h40 h60 h63 h64 h76 h78 h80 h84 h88 h100 h103 h104 h107 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s26124 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4144 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z994 24),(R Z5358 u84 84),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1833,(R Z6600 u64 64),Z1833,Z1833⟩,⟨(R u63 Z2792 63),(R (R Z7771 u40 40) u104 104),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u12 Z161 12),(R Z4784 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u24 Z1213 24),Z5675,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2212,(R (R Z6945 u64 64) u80 80),Z2212,Z2212⟩,(R u60 Z3009 60)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5093 u14 14) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1407,Z6118,Z1407,Z1407⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7323,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3363⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5178 u14 14) u78 78) u107 107),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6366,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2591 49),Z7498,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4175 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),(R Z5401 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1967,Z6636,Z1967,Z1967⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R Z7802 u40 40) u64 64) u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z263,(R Z4830 u103 103),Z263,Z263⟩,⟨Z1278,(R Z5838 u107 107),Z1278,Z1278⟩,⟨(R u60 (R u12 Z2262 12) 60),(R (R Z7099 u40 40) u104 104),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,(R u60 Z3068 60)⟩,⟨⟨Z495,(R (R Z5113 u14 14) u78 78),Z495,Z495⟩,⟨(R u12 Z1430 12),Z6190,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7379,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3495⟩,⟨⟨(R u12 Z782 12),(R Z5206 u84 84),(R u12 Z782 12),(R u12 Z782 12)⟩,⟨(R Z1629 u64 64),Z6410,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2651,(R Z7565 u64 64),Z2651,Z2651⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4492 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1144 u88 88),Z5479,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2083,Z6775,Z2083,Z2083⟩,⟨Z2893,Z7820,Z2893,Z2893⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z5057 u14 14) u78 78) u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1336,Z5996,Z1336,Z1336⟩,⟨(R u109 Z2319 109),(R (R Z7180 u40 40) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3206⟩,⟨⟨Z550,(R (R (R Z5132 u14 14) u78 78) u107 107),Z550,Z550⟩,⟨(R u93 Z1485 93),(R (R Z6264 u40 40) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2517 113),(R (R (R Z7436 u40 40) u80 80) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5261,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6508,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2748,(R (R Z7689 u40 40) u104 104),Z2748,Z2748⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4755 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1195 u88 88),(R (R Z5560 u103 103) u107 107),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2176,Z6836,Z2176,Z2176⟩,Z2979⟩,⟨⟨Z347,(R (R (R Z5075 u14 14) u78 78) u84 84),Z347,Z347⟩,⟨Z1369,Z6050,Z1369,Z1369⟩,⟨(R u109 Z2356 109),(R (R Z7270 u40 40) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u12 Z575 12),(R (R (R Z5153 u14 14) u78 78) u100 100),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1501 29),(R (R (R Z6318 u40 40) u80 80) u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2552 113),(R (R (R Z7463 u40 40) u80 80) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3651⟩,⟨⟨Z941,(R Z5328 u84 84),Z941,Z941⟩,⟨Z1783,Z6558,Z1783,Z1783⟩,⟨Z2773,Z7720,Z2773,Z2773⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4151 u14 14) u78 78) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z998,(R (R Z5373 u84 84) u100 100),Z998,Z998⟩,⟨(R Z1843 u40 40),(R (R Z6608 u40 40) u104 104),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u63 Z2801 63),(R (R (R Z7775 u40 40) u64 64) u104 104),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4791 u84 84) u103 103),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u24 Z1217 24),(R Z5694 u107 107),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2243,(R (R Z7010 u40 40) u104 104),Z2243,Z2243⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z406,(R (R Z5097 u14 14) u78 78),Z406,Z406⟩,⟨Z1413,Z6136,Z1413,Z1413⟩,⟨(R (R Z2456 u40 40) u64 64),Z7346,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3384⟩,⟨⟨Z729,(R (R Z5185 u14 14) u78 78),Z729,Z729⟩,⟨(R u29 Z1567 29),(R (R Z6372 u40 40) u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2605 113),(R (R Z7523 u40 40) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4224 u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1107 24),(R Z5410 u84 84),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1971 u104 104),Z6658,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u24 Z2847 24),(R (R Z7806 u40 40) u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z276,Z4844,Z276,Z276⟩,⟨(R u93 Z1292 93),Z5958,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z7143,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z5118 u14 14) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1440,(R (R Z6202 u40 40) u104 104),Z1440,Z1440⟩,⟨(R u49 Z2505 49),(R Z7397 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3501⟩,⟨⟨Z786,Z5220,Z786,Z786⟩,⟨(R Z1654 u88 88),(R (R Z6420 u40 40) u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R Z7596 u64 64),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4592 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,Z5499,Z1148,Z1148⟩,⟨Z2136,(R Z6783 u80 80),Z2136,Z2136⟩,⟨(R u113 Z2933 113),(R Z7832 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z310,(R (R Z5061 u14 14) u78 78),Z310,Z310⟩,⟨Z1347,Z6008,Z1347,Z1347⟩,⟨(R u109 Z2323 109),(R (R Z7201 u64 64) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z561 u76 76) u107 107),(R (R (R Z5138 u14 14) u78 78) u100 100),(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨(R u93 Z1489 93),Z6280,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2524 49),(R (R Z7443 u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3614⟩,⟨⟨Z906,(R (R Z5286 u103 103) u107 107),Z906,Z906⟩,⟨Z1736,Z6520,Z1736,Z1736⟩,⟨Z2755,Z7703,Z2755,Z2755⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4759 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1199 u88 88),(R Z5573 u107 107),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2183,Z6849,Z2183,Z2183⟩,Z2991⟩,⟨⟨(R Z351 u103 103),(R (R (R Z5079 u14 14) u78 78) u84 84),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1384,(R (R Z6070 u40 40) u104 104),Z1384,Z1384⟩,⟨(R u109 Z2361 109),(R Z7293 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3320⟩,⟨⟨(R u12 Z579 12),(R (R (R Z5159 u14 14) u78 78) u107 107),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1507 29),(R Z6324 u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2556 113),(R Z7468 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3680⟩,⟨⟨Z962,(R (R Z5334 u84 84) u107 107),Z962,Z962⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R Z6569 u40 40) u104 104),(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨Z2777,(R Z7732 u64 64),Z2777,Z2777⟩,(R (R Z3980 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1002 24),(R (R Z5380 u84 84) u100 100),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 Z1906 109),(R (R Z6616 u40 40) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2810,(R Z7781 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u1 Z195 1),(R Z4805 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1221 24),(R (R Z5726 u103 103) u107 107),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u60 Z2248 60),(R Z7021 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u65 Z441 65),(R (R Z5103 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1420 60),Z6154,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2460 u40 40) u64 64),(R (R Z7362 u40 40) u104 104),(R (R Z2460 u40 40) u64 64),(R (R Z2460 u40 40) u64 64)⟩,Z3460⟩,⟨⟨Z750,(R Z5195 u84 84),Z750,Z750⟩,⟨(R u93 Z1581 93),Z6384,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2615 113),(R (R Z7541 u40 40) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4308 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1120,Z5432,Z1120,Z1120⟩,⟨Z1975,(R (R Z6723 u40 40) u104 104),Z1975,Z1975⟩,⟨Z2871,(R (R Z7810 u40 40) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z286,Z4872,Z286,Z286⟩,⟨Z1321,(R Z5972 u80 80),Z1321,Z1321⟩,⟨(R u45 Z2306 45),(R (R Z7148 u40 40) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3158⟩,⟨⟨Z512,(R (R Z5122 u14 14) u78 78),Z512,Z512⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z6234 u80 80),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2509 113),(R Z7405 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3540⟩,⟨⟨(R u12 Z796 12),Z5230,(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6434,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2687 49),(R (R Z7606 u40 40) u104 104),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3816⟩⟩,⟨⟨⟨Z88,(R Z4644 u103 103),Z88,Z88⟩,⟨Z1167,Z5527,Z1167,Z1167⟩,⟨Z2159,(R Z6787 u80 80),Z2159,Z2159⟩,(R u60 Z2950 60)⟩,⟨⟨Z325,(R (R (R Z5065 u14 14) u78 78) u103 103),Z325,Z325⟩,⟨Z1354,(R Z6026 u64 64),Z1354,Z1354⟩,⟨(R u109 Z2328 109),Z7241,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3304⟩,⟨⟨(R u12 Z567 12),(R (R (R Z5142 u14 14) u78 78) u107 107),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1493 93),(R Z6294 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2528 49),(R (R Z7452 u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3632⟩,⟨⟨Z927,(R Z5314 u84 84),Z927,Z927⟩,⟨(R Z1759 u100 100),(R Z6530 u64 64),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2762,(R (R Z7708 u40 40) u104 104),Z2762,Z2762⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4763 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1205 24),Z5593,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2187,(R (R Z6859 u40 40) u104 104),Z2187,Z2187⟩,(R Z2995 u124 124)⟩,⟨⟨(R u24 Z356 24),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1391,Z6082,Z1391,Z1391⟩,⟨(R u45 Z2384 45),(R (R (R Z7299 u40 40) u80 80) u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3333⟩,⟨⟨(R u12 Z583 12),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u12 Z583 12),(R u12 Z583 12)⟩,⟨(R u93 Z1530 93),(R (R Z6346 u64 64) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2576 49),(R (R Z7473 u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3708⟩,⟨⟨(R Z983 u84 84),(R Z5341 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6578,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2781,(R (R Z7743 u40 40) u104 104),Z2781,Z2781⟩,(R (R Z4123 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4168 u14 14) u78 78) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1008 24),(R (R Z5392 u84 84) u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1948 u40 40),(R (R Z6624 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2835 u127 127),(R (R Z7797 u40 40) u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4818 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1226 24),(R Z5772 u100 100),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u12 Z2255 12),(R (R (R Z7074 u40 40) u80 80) u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u60 Z3061 60)⟩,⟨⟨Z459,(R (R Z5108 u14 14) u78 78),Z459,Z459⟩,⟨(R u60 Z1426 60),(R Z6176 u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7372 u40 40) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3465⟩,⟨⟨(R Z772 u80 80),(R (R Z5200 u84 84) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1593 93),Z6396,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2628,(R (R (R Z7545 u40 40) u64 64) u104 104),Z2628,Z2628⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4356,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1139,Z5459,Z1139,Z1139⟩,⟨Z1996,Z6757,Z1996,Z1996⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7815 u40 40) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4881 u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1329,Z5980,Z1329,Z1329⟩,⟨(R u109 Z2315 109),Z7168,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3195⟩,⟨⟨(R u12 Z519 12),(R (R (R Z5128 u14 14) u78 78) u100 100),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1474 29),Z6242,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2513 113),(R Z7417 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3550⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5253,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6498,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2719 113),Z7619,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4751 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1190,(R Z5536 u107 107),Z1190,Z1190⟩,⟨Z2165,(R (R Z6810 u40 40) u104 104),Z2165,Z2165⟩,(R u60 Z2961 60)⟩,⟨⟨Z332,(R (R Z5069 u14 14) u78 78),Z332,Z332⟩,⟨Z1358,Z6038,Z1358,Z1358⟩,⟨(R u45 Z2332 45),(R (R Z7257 u40 40) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R u12 Z571 12),(R (R (R Z5148 u14 14) u78 78) u100 100),(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u93 Z1497 93),(R Z6308 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2532 49),(R Z7459 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3642⟩,⟨⟨(R Z932 u84 84),(R Z5318 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1763,Z6542,Z1763,Z1763⟩,⟨Z2769,Z7712,Z2769,Z2769⟩,Z3881⟩⟩,⟨⟨⟨Z139,Z4770,Z139,Z139⟩,⟨(R u24 Z1209 24),Z5645,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2199,Z6865,Z2199,Z2199⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u24 Z367 24),(R (R Z5089 u14 14) u78 78),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1396,Z6102,Z1396,Z1396⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7303 u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3352⟩,⟨⟨(R u12 Z590 12),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1553,Z6358,Z1553,Z1553⟩,⟨(R u49 Z2586 49),(R (R Z7488 u64 64) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3719⟩,⟨⟨Z988,(R Z5350 u84 84),Z988,Z988⟩,⟨Z1826,Z6588,Z1826,Z1826⟩,⟨Z2785,(R (R (R Z7747 u40 40) u64 64) u104 104),Z2785,Z2785⟩,(R (R Z4130 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4145 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z995 24),(R Z5359 u84 84),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1834,(R (R Z6602 u40 40) u104 104),Z1834,Z1834⟩,⟨(R u63 Z2795 63),(R (R Z7772 u40 40) u104 104),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z164,(R Z4785 u84 84),Z164,Z164⟩,⟨(R u24 Z1214 24),(R (R Z5681 u103 103) u107 107),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2214,(R (R Z6951 u40 40) u104 104),Z2214,Z2214⟩,Z3015⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z5094 u14 14) u78 78) u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1408,Z6126,Z1408,Z1408⟩,⟨(R u109 Z2412 109),Z7325,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3373⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5179 u14 14) u78 78) u107 107),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z6368,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2602 113),(R Z7500 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4176 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),(R (R Z5403 u84 84) u107 107),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1968,Z6644,Z1968,Z1968⟩,⟨Z2840,(R (R Z7803 u40 40) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z269 u14 14),Z4831,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u93 Z1281 93),Z5845,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z7100,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,(R u60 Z3072 60)⟩,⟨⟨Z505,(R (R Z5115 u14 14) u78 78),Z505,Z505⟩,⟨(R u60 Z1431 60),Z6192,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u49 Z2490 49),Z7386,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3496⟩,⟨⟨(R u12 Z783 12),Z5208,(R u12 Z783 12),(R u12 Z783 12)⟩,⟨Z1639,Z6414,Z1639,Z1639⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z7566 u64 64),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4524 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1145 u88 88),(R Z5484 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2084 45),(R Z6779 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),Z7821,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z300,(R (R Z5058 u14 14) u78 78),Z300,Z300⟩,⟨Z1342,(R (R Z5998 u40 40) u104 104),Z1342,Z1342⟩,⟨(R u109 Z2320 109),(R Z7191 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3207⟩,⟨⟨Z555,(R (R Z5133 u14 14) u78 78),Z555,Z555⟩,⟨(R u93 Z1486 93),Z6270,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2518 113),(R Z7437 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5263,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,Z6512,Z1723,Z1723⟩,⟨Z2749,(R Z7696 u64 64),Z2749,Z2749⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4756 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1196 u88 88),(R Z5561 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2177,Z6837,Z2177,Z2177⟩,Z2982⟩,⟨⟨(R Z348 u103 103),(R (R (R Z5076 u14 14) u78 78) u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1380,Z6058,Z1380,Z1380⟩,⟨(R u109 Z2357 109),(R (R (R Z7271 u40 40) u64 64) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3317⟩,⟨⟨(R u12 Z576 12),(R (R (R Z5155 u14 14) u78 78) u100 100),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u29 Z1502 29),(R (R (R Z6320 u40 40) u80 80) u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2553 113),(R (R (R Z7464 u40 40) u80 80) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3656⟩,⟨⟨Z957,(R Z5329 u84 84),Z957,Z957⟩,⟨Z1788,Z6560,Z1788,Z1788⟩,⟨Z2774,Z7721,Z2774,Z2774⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4152 u14 14) u78 78) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,(R (R (R Z5374 u84 84) u100 100) u103 103),Z999,Z999⟩,⟨Z1871,(R (R Z6610 u40 40) u104 104),Z1871,Z1871⟩,⟨Z2803,Z7776,Z2803,Z2803⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4799,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u24 Z1218 24),Z5698,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u60 Z2245 60),(R (R Z7011 u40 40) u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R (R (R Z3048 u107 107) u124 124) u127 127)⟩,⟨⟨(R u1 Z408 1),(R (R Z5098 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u12 Z1416 12),(R (R Z6138 u40 40) u104 104),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2457 u40 40),Z7349,(R Z2457 u40 40),(R Z2457 u40 40)⟩,Z3385⟩,⟨⟨Z746,(R (R Z5188 u14 14) u78 78),Z746,Z746⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6376,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2612 113),(R (R Z7531 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4240,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1108 24),Z5420,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1972 u104 104),Z6676,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u24 Z2853 24),(R (R (R Z7807 u40 40) u64 64) u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z277,(R Z4851 u103 103),Z277,Z277⟩,⟨(R u93 Z1293 93),Z5962,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2297 45),(R (R Z7145 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z509 u76 76),(R (R (R Z5119 u14 14) u78 78) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z6204 u40 40) u104 104),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u113 Z2506 113),(R Z7398 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3505⟩,⟨⟨Z787,Z5224,Z787,Z787⟩,⟨(R Z1655 u80 80),Z6426,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R Z7597 u40 40) u104 104),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4608,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1154 24),Z5516,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2145,(R Z6784 u80 80),Z2145,Z2145⟩,⟨Z2942,Z7840,Z2942,Z2942⟩⟩,⟨⟨Z320,(R (R Z5062 u14 14) u78 78),Z320,Z320⟩,⟨Z1348,Z6014,Z1348,Z1348⟩,⟨(R u109 Z2324 109),(R (R Z7207 u40 40) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z5139 u14 14) u78 78),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u93 Z1490 93),Z6282,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2525 49),(R Z7444 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3615⟩,⟨⟨Z907,(R Z5287 u103 103),Z907,Z907⟩,⟨Z1737,Z6522,Z1737,Z1737⟩,⟨Z2757,(R (R Z7705 u40 40) u104 104),Z2757,Z2757⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1202 24),(R Z5575 u107 107),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2184,(R (R Z6856 u40 40) u104 104),Z2184,Z2184⟩,Z2992⟩,⟨⟨(R Z352 u103 103),(R (R (R (R Z5080 u14 14) u78 78) u84 84) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1385,(R (R Z6072 u40 40) u104 104),Z1385,Z1385⟩,⟨(R u109 Z2363 109),(R Z7296 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3325⟩,⟨⟨(R u12 Z580 12),(R (R Z5160 u14 14) u78 78),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1509 29),(R Z6326 u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2557 113),(R Z7469 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3682⟩,⟨⟨Z979,(R Z5335 u84 84),Z979,Z979⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R Z6570 u40 40) u104 104),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z2778,(R (R Z7733 u40 40) u104 104),Z2778,Z2778⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,(R Z5383 u84 84),Z1005,Z1005⟩,⟨(R Z1920 u103 103),(R (R Z6618 u40 40) u104 104),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2817,Z7782,Z2817,Z2817⟩⟩,⟨⟨Z218,Z4809,Z218,Z218⟩,⟨(R u24 Z1222 24),(R Z5727 u103 103),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u12 Z2249 12),(R Z7036 u64 64),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u60 Z3055 60)⟩,⟨⟨(R u65 Z446 65),(R (R Z5104 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1422 60),Z6156,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R Z2461 u40 40) u64 64),Z7364,(R (R Z2461 u40 40) u64 64),(R (R Z2461 u40 40) u64 64)⟩,Z3462⟩,⟨⟨Z767,(R Z5196 u84 84),Z767,Z767⟩,⟨(R u93 Z1582 93),Z6386,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2616 113),(R (R Z7542 u40 40) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4332 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,Z5443,Z1127,Z1127⟩,⟨(R Z1976 u104 104),(R Z6749 u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2877,(R (R (R Z7811 u40 40) u64 64) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z289,Z4874,Z289,Z289⟩,⟨Z1322,Z5974,Z1322,Z1322⟩,⟨(R (R u45 Z2312 45) u61 61),Z7152,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u12 Z513 12),(R (R Z5123 u14 14) u78 78),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1468 29),(R Z6236 u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2510 113),(R Z7412 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3545⟩,⟨⟨Z797,Z5231,Z797,Z797⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6446 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2688 49),(R (R Z7608 u40 40) u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4668,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1174,(R Z5532 u100 100),Z1174,Z1174⟩,⟨Z2160,(R Z6789 u80 80),Z2160,Z2160⟩,(R u60 Z2957 60)⟩,⟨⟨Z328,(R (R Z5066 u14 14) u78 78),Z328,Z328⟩,⟨Z1355,(R Z6028 u64 64),Z1355,Z1355⟩,⟨Z2329,Z7245,Z2329,Z2329⟩,Z3305⟩,⟨⟨(R u12 Z568 12),(R (R Z5143 u14 14) u78 78),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1494 93),(R Z6296 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z7453 u40 40) u80 80) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3633⟩,⟨⟨Z929,(R Z5315 u84 84),Z929,Z929⟩,⟨(R Z1760 u100 100),Z6534,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2763,(R (R Z7709 u40 40) u104 104),Z2763,Z2763⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4764 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1206 24),Z5603,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2188,(R (R Z6860 u40 40) u104 104),Z2188,Z2188⟩,(R Z2996 u124 124)⟩,⟨⟨(R u24 Z359 24),(R (R (R Z5084 u14 14) u78 78) u84 84),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1393,Z6084,Z1393,Z1393⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7300 u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3335⟩,⟨⟨(R u12 Z584 12),(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),(R u12 Z584 12),(R u12 Z584 12)⟩,⟨(R u93 Z1531 93),(R (R Z6348 u64 64) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2577 49),(R Z7475 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3710⟩,⟨⟨(R Z984 u84 84),(R (R Z5342 u84 84) u100 100),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1820,Z6582,Z1820,Z1820⟩,⟨Z2782,(R (R Z7744 u40 40) u104 104),Z2782,Z2782⟩,(R (R Z4124 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4171 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R (R Z5393 u84 84) u103 103),Z1042,Z1042⟩,⟨Z1956,(R (R (R Z6626 u40 40) u64 64) u104 104),Z1956,Z1956⟩,⟨(R Z2836 u103 103),(R (R Z7798 u40 40) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z244,Z4821,Z244,Z244⟩,⟨(R u24 Z1227 24),(R (R Z5824 u103 103) u107 107),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z7075 u80 80),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,(R u60 Z3062 60)⟩,⟨⟨(R u12 Z462 12),(R (R (R Z5109 u14 14) u78 78) u107 107),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u12 Z1427 12),Z6178,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R Z2484 u80 80),(R (R Z7373 u40 40) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3488⟩,⟨⟨(R Z773 u80 80),(R (R Z5202 u84 84) u107 107),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1604 u127 127),(R Z6398 u64 64),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u60 Z2645 60),Z7546,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4364,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,Z5460,Z1140,Z1140⟩,⟨(R Z1998 u40 40),Z6761,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R (R Z7816 u40 40) u64 64) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z296,Z4887,Z296,Z296⟩,⟨Z1330,Z5988,Z1330,Z1330⟩,⟨(R u109 Z2316 109),(R Z7172 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3198⟩,⟨⟨(R u12 Z522 12),(R (R Z5129 u14 14) u78 78),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1475 29),Z6254,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2514 113),(R Z7419 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3559⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5254,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6500,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2731,(R Z7622 u64 64),Z2731,Z2731⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1191,Z5537,Z1191,Z1191⟩,⟨Z2166,Z6815,Z2166,Z2166⟩,(R u60 Z2962 60)⟩,⟨⟨Z334,(R (R Z5071 u14 14) u78 78),Z334,Z334⟩,⟨Z1359,(R Z6042 u80 80),Z1359,Z1359⟩,⟨(R u45 Z2334 45),(R (R Z7266 u40 40) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R u12 Z572 12),(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R u93 Z1498 93),(R Z6310 u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2549 113),(R (R Z7460 u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3644⟩,⟨⟨(R Z933 u84 84),(R (R Z5319 u84 84) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1765,Z6546,Z1765,Z1765⟩,⟨Z2770,Z7714,Z2770,Z2770⟩,Z3882⟩⟩,⟨⟨⟨Z141,Z4773,Z141,Z141⟩,⟨(R u24 Z1210 24),(R Z5657 u107 107),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2203,(R (R Z6893 u40 40) u104 104),Z2203,Z2203⟩,(R u60 Z3002 60)⟩,⟨⟨(R u24 Z370 24),(R (R Z5090 u14 14) u78 78),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1401,Z6106,Z1401,Z1401⟩,⟨(R u45 Z2395 45),(R Z7305 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3353⟩,⟨⟨(R u12 Z591 12),(R (R (R Z5172 u14 14) u78 78) u107 107),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R u29 Z1554 29),Z6360,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2587 49),(R (R Z7493 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3721⟩,⟨⟨(R u24 Z990 24),(R Z5352 u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1827,Z6590,Z1827,Z1827⟩,⟨Z2786,(R Z7762 u64 64),Z2786,Z2786⟩,(R (R Z4132 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4147 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z996 24),(R (R Z5363 u84 84) u100 100),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1838,(R (R Z6604 u40 40) u104 104),Z1838,Z1838⟩,⟨(R u63 Z2796 63),(R (R Z7773 u40 40) u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4787 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u24 Z1215 24),(R Z5682 u103 103),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2215,Z6952,Z2215,Z2215⟩,(R u63 Z3018 63)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5095 u14 14) u78 78),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1409,Z6130,Z1409,Z1409⟩,⟨Z2435,Z7344,Z2435,Z2435⟩,Z3375⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5181 u14 14) u78 78) u107 107),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z6369 u40 40) u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2603 113),(R (R Z7514 u40 40) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4183 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),(R (R Z5404 u84 84) u107 107),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,Z6648,Z1969,Z1969⟩,⟨Z2841,(R (R Z7804 u40 40) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R Z272 u14 14),Z4833,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u93 Z1286 93),(R Z5853 u107 107),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),(R (R Z7120 u40 40) u104 104),(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5116 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z6194,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u49 Z2491 49),(R Z7387 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3498⟩,⟨⟨(R u12 Z784 12),Z5210,(R u12 Z784 12),(R u12 Z784 12)⟩,⟨Z1645,Z6416,Z1645,Z1645⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7580 u40 40) u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4556 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,(R Z5486 u103 103),Z1146,Z1146⟩,⟨(R u109 Z2115 109),(R Z6780 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),Z7828,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z308,(R (R Z5059 u14 14) u78 78),Z308,Z308⟩,⟨Z1344,(R (R Z6000 u40 40) u104 104),Z1344,Z1344⟩,⟨(R u109 Z2321 109),(R Z7195 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3208⟩,⟨⟨(R Z559 u76 76),(R (R Z5134 u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1487 93),Z6276,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2521 113),(R Z7438 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3591⟩,⟨⟨Z883,Z5266,Z883,Z883⟩,⟨Z1729,Z6516,Z1729,Z1729⟩,⟨Z2750,(R (R Z7697 u40 40) u104 104),Z2750,Z2750⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4757 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1197 u88 88),Z5567,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2178,(R (R Z6840 u40 40) u104 104),Z2178,Z2178⟩,Z2989⟩,⟨⟨(R Z349 u103 103),(R (R (R Z5077 u14 14) u78 78) u84 84),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1382,Z6062,Z1382,Z1382⟩,⟨(R u109 Z2358 109),Z7280,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3318⟩,⟨⟨(R u12 Z577 12),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u29 Z1504 29),(R Z6321 u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2554 113),(R (R (R Z7466 u40 40) u80 80) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3675⟩,⟨⟨Z959,(R (R Z5330 u84 84) u100 100),Z959,Z959⟩,⟨Z1789,Z6564,Z1789,Z1789⟩,⟨Z2775,(R Z7729 u64 64),Z2775,Z2775⟩,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4155 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1000 24),(R (R Z5375 u84 84) u100 100),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u45 Z1873 45),(R (R Z6612 u40 40) u104 104),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2804 63),Z7778,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4802,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u24 Z1219 24),Z5700,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u12 Z2246 12),(R (R Z7014 u40 40) u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R (R Z3049 u107 107) u124 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z5100 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1417 60),(R (R Z6140 u40 40) u104 104),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2458 u64 64),Z7351,(R Z2458 u64 64),(R Z2458 u64 64)⟩,Z3390⟩,⟨⟨Z747,(R Z5193 u84 84),Z747,Z747⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6378,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2613 113),(R (R Z7539 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4260 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1111 24),Z5422,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1973 u104 104),(R Z6698 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2867,(R (R Z7808 u40 40) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z283,Z4852,Z283,Z283⟩,⟨Z1304,Z5966,Z1304,Z1304⟩,⟨(R u45 Z2298 45),(R (R Z7146 u40 40) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z510 u78 78),(R (R Z5120 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z6210,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2507 113),(R (R (R Z7403 u40 40) u80 80) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3506⟩,⟨⟨(R u12 Z794 12),(R Z5227 u103 103),(R u12 Z794 12),(R u12 Z794 12)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6428,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2681,Z7599,Z2681,Z2681⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4616,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1155 24),(R Z5524 u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2154,(R (R (R Z6785 u40 40) u80 80) u104 104),Z2154,Z2154⟩,⟨Z2946,(R Z7851 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z321,(R (R (R Z5063 u14 14) u78 78) u100 100),Z321,Z321⟩,⟨Z1349,Z6020,Z1349,Z1349⟩,⟨(R u109 Z2325 109),Z7223,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z563 u76 76) u107 107),(R (R (R Z5140 u14 14) u78 78) u103 103),(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨(R u93 Z1491 93),Z6286,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2526 49),(R (R (R Z7445 u40 40) u80 80) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3618⟩,⟨⟨Z908,(R Z5288 u103 103),Z908,Z908⟩,⟨Z1755,Z6524,Z1755,Z1755⟩,⟨Z2758,(R (R Z7706 u40 40) u104 104),Z2758,Z2758⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4761 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1203 24),Z5577,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2185,(R (R Z6857 u40 40) u104 104),Z2185,Z2185⟩,(R Z2993 u124 124)⟩,⟨⟨Z353,(R (R (R Z5081 u14 14) u78 78) u84 84),Z353,Z353⟩,⟨Z1388,Z6074,Z1388,Z1388⟩,⟨Z2382,(R Z7297 u80 80),Z2382,Z2382⟩,Z3328⟩,⟨⟨(R u12 Z581 12),(R (R Z5161 u14 14) u78 78),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1527 93),(R Z6328 u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2558 113),(R Z7470 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3684⟩,⟨⟨Z980,(R Z5336 u84 84),Z980,Z980⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6572 u40 40) u104 104),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2779,(R (R Z7741 u40 40) u104 104),Z2779,Z2779⟩,(R Z4028 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4164 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1006 24),(R Z5385 u84 84),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1924,(R (R Z6620 u40 40) u104 104),Z1924,Z1924⟩,⟨Z2820,Z7785,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z221 65),Z4811,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1224 24),(R Z5728 u103 103),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u60 Z2250 60),(R (R Z7060 u40 40) u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5105 u14 14) u78 78) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z6170,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2467,(R (R Z7370 u40 40) u104 104),Z2467,Z2467⟩,Z3463⟩,⟨⟨Z768,(R Z5197 u84 84),Z768,Z768⟩,⟨(R u93 Z1590 93),Z6388,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2617 113),(R (R Z7543 u40 40) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4336,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R Z5448 u107 107),Z1128,Z1128⟩,⟨Z1989,Z6753,Z1989,Z1989⟩,⟨(R Z2887 u104 104),(R (R Z7813 u40 40) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z292,(R Z4878 u103 103),Z292,Z292⟩,⟨Z1323,Z5976,Z1323,Z1323⟩,⟨(R u109 Z2313 109),Z7154,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u12 Z517 12),(R (R Z5125 u14 14) u78 78),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1469 29),Z6238,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z7415 u40 40) u80 80) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3546⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5247,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6494,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2708 113),Z7612,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4680 u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1186,(R Z5534 u103 103),Z1186,Z1186⟩,⟨Z2162,(R (R Z6798 u40 40) u104 104),Z2162,Z2162⟩,(R u60 Z2958 60)⟩,⟨⟨Z329,(R (R (R Z5067 u14 14) u78 78) u107 107),Z329,Z329⟩,⟨Z1356,Z6030,Z1356,Z1356⟩,⟨(R u45 Z2330 45),(R (R Z7249 u40 40) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3306⟩,⟨⟨(R u12 Z569 12),(R (R Z5144 u14 14) u78 78),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1495 93),(R Z6298 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2530 49),(R Z7454 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3639⟩,⟨⟨(R Z930 u84 84),(R Z5316 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1761 u100 100),(R (R Z6538 u40 40) u104 104),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2764,(R (R Z7710 u40 40) u104 104),Z2764,Z2764⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4766 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1207 24),(R Z5627 u103 103),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2197,(R (R Z6861 u40 40) u104 104),Z2197,Z2197⟩,(R Z2998 u124 124)⟩,⟨⟨(R u24 Z361 24),(R (R (R Z5086 u14 14) u78 78) u84 84),(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1394,Z6086,Z1394,Z1394⟩,⟨(R u45 Z2386 45),(R Z7301 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3339⟩,⟨⟨(R u12 Z585 12),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1533 93),Z6350,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2578 49),(R Z7476 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3716⟩,⟨⟨(R Z985 u84 84),(R Z5345 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1821,Z6584,Z1821,Z1821⟩,⟨Z2783,(R (R Z7745 u40 40) u104 104),Z2783,Z2783⟩,(R (R (R Z4126 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4172 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),(R (R Z5395 u84 84) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1957,(R (R (R Z6628 u40 40) u64 64) u104 104),Z1957,Z1957⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7799 u40 40) u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z247,Z4822,Z247,Z247⟩,⟨Z1254,(R (R Z5826 u103 103) u107 107),Z1254,Z1254⟩,⟨(R u60 Z2259 60),(R Z7078 u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u12 Z473 12),(R (R Z5110 u14 14) u78 78),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u60 Z1428 60),Z6180,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7375 u40 40) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3489⟩,⟨⟨(R Z774 u80 80),(R Z5203 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,Z6406,Z1606,Z1606⟩,⟨(R u60 Z2646 60),Z7547,(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4392 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1142 u88 88),(R Z5469 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1999 u40 40),Z6768,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z7817 u40 40) u64 64) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z297 u78 78),Z4896,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1333,Z5990,Z1333,Z1333⟩,⟨(R u109 Z2317 109),(R Z7173 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3199⟩,⟨⟨Z524,(R (R (R Z5130 u14 14) u78 78) u103 103),Z524,Z524⟩,⟨(R (R u29 Z1483 29) u61 61),Z6258,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2515 113),(R Z7434 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5256,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6502 u40 40) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2734,Z7628,Z2734,Z2734⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4753 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1192,Z5538,Z1192,Z1192⟩,⟨Z2174,(R (R Z6831 u40 40) u104 104),Z2174,Z2174⟩,Z2965⟩,⟨⟨Z340,(R (R (R Z5073 u14 14) u78 78) u84 84),Z340,Z340⟩,⟨Z1360,Z6046,Z1360,Z1360⟩,⟨(R u45 Z2335 45),(R (R Z7267 u40 40) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u12 Z573 12),(R (R (R (R Z5151 u14 14) u78 78) u100 100) u107 107),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1499 93),(R Z6314 u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2550 113),(R (R (R Z7461 u40 40) u80 80) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3645⟩,⟨⟨Z934,(R (R Z5321 u84 84) u107 107),Z934,Z934⟩,⟨Z1770,Z6550,Z1770,Z1770⟩,⟨Z2771,Z7715,Z2771,Z2771⟩,Z3883⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4779,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u24 Z1211 24),Z5658,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2209,(R (R (R Z6938 u40 40) u80 80) u104 104),Z2209,Z2209⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z380,(R (R Z5091 u14 14) u78 78),Z380,Z380⟩,⟨Z1404,(R Z6110 u80 80),Z1404,Z1404⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z7312 u40 40) u104 104),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3357⟩,⟨⟨Z618,(R (R Z5173 u14 14) u78 78),Z618,Z618⟩,⟨(R u29 Z1555 29),Z6362,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2588 49),Z7494,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3722⟩,⟨⟨Z992,(R (R Z5353 u84 84) u100 100),Z992,Z992⟩,⟨Z1828,Z6596,Z1828,Z1828⟩,⟨Z2787,(R (R Z7769 u40 40) u104 104),Z2787,Z2787⟩,(R (R Z4136 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4148 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z997,(R Z5368 u84 84),Z997,Z997⟩,⟨(R Z1840 u40 40),(R (R Z6606 u40 40) u104 104),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2797,(R (R Z7774 u40 40) u104 104),Z2797,Z2797⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4788 u84 84),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1216 24),(R Z5693 u107 107),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2242,(R (R Z6993 u40 40) u104 104),Z2242,Z2242⟩,(R (R (R Z3046 u107 107) u124 124) u127 127)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z5096 u14 14) u78 78) u107 107),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1412,Z6134,Z1412,Z1412⟩,⟨Z2448,(R (R Z7345 u40 40) u104 104),Z2448,Z2448⟩,Z3382⟩,⟨⟨Z724,(R (R Z5183 u14 14) u78 78),Z724,Z724⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6370 u40 40) u104 104),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2604 113),Z7519,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3756⟩⟩,⟨⟨⟨Z35,(R (R Z4184 u14 14) u78 78),Z35,Z35⟩,⟨Z1095,(R Z5408 u84 84),Z1095,Z1095⟩,⟨Z1970,Z6656,Z1970,Z1970⟩,⟨(R u24 Z2844 24),(R (R Z7805 u40 40) u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z273 u14 14),Z4836,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u93 Z1287 93),Z5954,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),(R (R Z7137 u40 40) u104 104),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z5117 u14 14) u78 78) u100 100),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z6198,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u49 Z2497 49),(R Z7391 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3500⟩,⟨⟨Z785,Z5211,Z785,Z785⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6418 u40 40) u104 104),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z7589 u40 40) u104 104),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4576 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1147 u88 88),(R Z5495 u107 107),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6782 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),Z7830,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z309,(R (R Z5060 u14 14) u78 78),Z309,Z309⟩,⟨Z1345,Z6006,Z1345,Z1345⟩,⟨(R u109 Z2322 109),(R Z7199 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3209⟩,⟨⟨(R (R Z560 u76 76) u107 107),(R (R Z5136 u14 14) u78 78),(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨(R u93 Z1488 93),Z6278,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2522,(R Z7441 u80 80),Z2522,Z2522⟩,Z3613⟩,⟨⟨Z894,(R (R Z5271 u100 100) u107 107),Z894,Z894⟩,⟨Z1735,Z6518,Z1735,Z1735⟩,⟨Z2754,Z7698,Z2754,Z2754⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4758 u14 14) u78 78) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1198 u88 88),(R Z5572 u107 107),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2182,(R (R Z6848 u40 40) u104 104),Z2182,Z2182⟩,Z2990⟩,⟨⟨(R Z350 u103 103),(R (R (R (R Z5078 u14 14) u78 78) u84 84) u100 100),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1383,Z6066,Z1383,Z1383⟩,⟨(R u109 Z2360 109),(R Z7291 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3319⟩,⟨⟨(R u12 Z578 12),(R (R Z5158 u14 14) u78 78),(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R u29 Z1505 29),(R Z6322 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2555 113),(R (R (R (R Z7467 u40 40) u64 64) u80 80) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3677⟩,⟨⟨Z960,(R (R Z5332 u84 84) u103 103),Z960,Z960⟩,⟨Z1791,(R Z6568 u64 64),Z1791,Z1791⟩,⟨Z2776,Z7730,Z2776,Z2776⟩,(R (R Z3978 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4156 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1001 24),(R (R (R Z5376 u84 84) u100 100) u107 107),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z1905 109),(R (R Z6614 u40 40) u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2807 63),Z7780,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4804,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u24 Z1220 24),(R Z5725 u103 103),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2247,Z7017,Z2247,Z2247⟩,(R (R (R Z3050 u107 107) u124 124) u127 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5102 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1419 12),Z6150,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2459 u40 40) u64 64),(R (R Z7354 u40 40) u104 104),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,Z3434⟩,⟨⟨Z748,(R Z5194 u84 84),Z748,Z748⟩,⟨(R u93 Z1580 93),Z6382,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2614 113),(R (R Z7540 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4264 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,(R Z5425 u107 107),Z1114,Z1114⟩,⟨(R Z1974 u104 104),Z6704,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2868,(R (R Z7809 u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z285,Z4854,Z285,Z285⟩,⟨Z1307,(R Z5970 u80 80),Z1307,Z1307⟩,⟨(R u45 Z2299 45),(R (R Z7147 u40 40) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R (R Z5121 u14 14) u78 78) u107 107),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z6224,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2508 113),(R Z7404 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3528⟩,⟨⟨(R u12 Z795 12),(R Z5229 u107 107),(R u12 Z795 12),(R u12 Z795 12)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6430,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2682 49),(R (R Z7605 u40 40) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3813⟩⟩,⟨⟨⟨Z87,(R Z4636 u103 103),Z87,Z87⟩,⟨(R u24 Z1158 24),(R Z5526 u107 107),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2156,(R Z6786 u80 80),Z2156,Z2156⟩,(R u60 Z2947 60)⟩,⟨⟨Z323,(R (R Z5064 u14 14) u78 78),Z323,Z323⟩,⟨Z1353,Z6024,Z1353,Z1353⟩,⟨(R u109 Z2326 109),(R (R Z7240 u40 40) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u12 Z566 12),(R (R Z5141 u14 14) u78 78),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u93 Z1492 93),Z6288,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2527 49),(R Z7447 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3619⟩,⟨⟨Z926,(R Z5313 u84 84),Z926,Z926⟩,⟨Z1756,Z6528,Z1756,Z1756⟩,⟨Z2760,(R (R Z7707 u40 40) u104 104),Z2760,Z2760⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4762 u14 14) u78 78) u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1204 24),Z5587,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2186,(R (R Z6858 u40 40) u104 104),Z2186,Z2186⟩,(R Z2994 u124 124)⟩,⟨⟨Z354,(R (R (R (R Z5082 u14 14) u78 78) u84 84) u107 107),Z354,Z354⟩,⟨Z1389,Z6078,Z1389,Z1389⟩,⟨(R u45 Z2383 45),(R Z7298 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3331⟩,⟨⟨(R u12 Z582 12),(R (R Z5163 u14 14) u78 78),(R u12 Z582 12),(R u12 Z582 12)⟩,⟨(R u93 Z1528 93),(R Z6344 u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2575,(R Z7471 u80 80),Z2575,Z2575⟩,Z3686⟩,⟨⟨Z981,(R Z5340 u84 84),Z981,Z981⟩,⟨(R (R Z1815 u100 100) u107 107),Z6574,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2780,(R (R Z7742 u40 40) u104 104),Z2780,Z2780⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4167 u14 14) u78 78) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1007 24),(R (R (R Z5391 u84 84) u103 103) u107 107),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1943,(R (R Z6622 u40 40) u104 104),Z1943,Z1943⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7796 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4815,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1225 24),Z5743,(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z7069 u80 80),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,(R u60 Z3060 60)⟩,⟨⟨Z455,(R (R (R Z5107 u14 14) u78 78) u103 103),Z455,Z455⟩,⟨(R u12 Z1425 12),(R Z6174 u80 80),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2473,(R (R Z7371 u40 40) u104 104),Z2473,Z2473⟩,Z3464⟩,⟨⟨(R Z771 u80 80),(R (R Z5198 u84 84) u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1591 93),Z6392,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2626,(R (R Z7544 u40 40) u104 104),Z2626,Z2626⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4340 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1131,(R Z5456 u103 103),Z1131,Z1131⟩,⟨Z1994,(R (R Z6756 u40 40) u104 104),Z1994,Z1994⟩,⟨(R Z2888 u88 88),(R (R (R Z7814 u40 40) u64 64) u104 104),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4879 u103 103),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1327,Z5978,Z1327,Z1327⟩,⟨(R u109 Z2314 109),(R Z7157 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u12 Z518 12),(R (R Z5127 u14 14) u78 78),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1473 29),Z6240,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2512 113),(R Z7416 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3547⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5248 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6496,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2713 113),Z7614,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4716,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1187,Z5535,Z1187,Z1187⟩,⟨Z2164,Z6803,Z2164,Z2164⟩,(R u60 Z2959 60)⟩,⟨⟨Z331,(R (R Z5068 u14 14) u78 78),Z331,Z331⟩,⟨Z1357,Z6034,Z1357,Z1357⟩,⟨(R u45 Z2331 45),Z7250,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3310⟩,⟨⟨(R u12 Z570 12),(R (R Z5146 u14 14) u78 78),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u93 Z1496 93),(R Z6300 u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2531 49),(R Z7455 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3641⟩,⟨⟨(R Z931 u84 84),(R (R Z5317 u84 84) u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1762 u100 100),(R (R Z6540 u40 40) u104 104),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2768,(R (R (R Z7711 u40 40) u64 64) u104 104),Z2768,Z2768⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4768 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1208 24),Z5633,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2198,(R (R (R Z6862 u40 40) u64 64) u104 104),Z2198,Z2198⟩,Z2999⟩,⟨⟨(R u24 Z365 24),(R (R Z5088 u14 14) u78 78),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1395,Z6090,Z1395,Z1395⟩,⟨(R u45 Z2393 45),(R Z7302 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3351⟩,⟨⟨(R u12 Z588 12),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R u93 Z1535 93),Z6352,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2579 49),(R (R Z7478 u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3718⟩,⟨⟨(R Z986 u84 84),(R Z5347 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1822,Z6586,Z1822,Z1822⟩,⟨Z2784,(R (R Z7746 u40 40) u104 104),Z2784,Z2784⟩,(R (R (R Z4128 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4173 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),(R Z5398 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1960,Z6630,Z1960,Z1960⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7801 u40 40) u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z250,Z4824,Z250,Z250⟩,⟨(R u29 Z1255 29),(R Z5828 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R (R Z7087 u40 40) u104 104),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u12 Z475 12),(R (R Z5111 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z6182,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7377,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3491⟩,⟨⟨Z776,(R Z5204 u84 84),Z776,Z776⟩,⟨(R u24 Z1623 24),Z6408,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u60 Z2648 60),(R Z7556 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4408,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1143 u88 88),(R Z5473 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2001 u40 40),(R (R Z6771 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7819,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z298 u78 78),Z4899,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1335,Z5994,Z1335,Z1335⟩,⟨(R u109 Z2318 109),Z7177,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3205⟩,⟨⟨Z531,(R (R Z5131 u14 14) u78 78),Z531,Z531⟩,⟨(R u93 Z1484 93),(R (R Z6262 u40 40) u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2516 113),(R Z7435 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5260 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6504 u40 40) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2743,(R Z7632 u64 64),Z2743,Z2743⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4754 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1193,(R Z5559 u103 103),Z1193,Z1193⟩,⟨Z2175,Z6832,Z2175,Z2175⟩,Z2978⟩,⟨⟨Z343,(R (R (R Z5074 u14 14) u78 78) u84 84),Z343,Z343⟩,⟨Z1368,Z6048,Z1368,Z1368⟩,⟨(R u45 Z2337 45),(R (R Z7269 u40 40) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u12 Z574 12),(R (R (R Z5152 u14 14) u78 78) u100 100),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1500,(R Z6316 u80 80),Z1500,Z1500⟩,⟨(R u113 Z2551 113),(R (R (R Z7462 u40 40) u80 80) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3649⟩,⟨⟨Z936,(R Z5322 u84 84),Z936,Z936⟩,⟨Z1782,Z6554,Z1782,Z1782⟩,⟨Z2772,Z7716,Z2772,Z2772⟩,Z3884⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4780,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u24 Z1212 24),(R (R Z5666 u100 100) u107 107),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2210,(R Z6939 u80 80),Z2210,Z2210⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z5092 u14 14) u78 78) u100 100),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1406,Z6114,Z1406,Z1406⟩,⟨(R u45 Z2397 45),Z7313,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3359⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5176 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z6364,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2589 49),Z7497,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3733⟩,⟨⟨Z993,(R (R Z5357 u84 84) u107 107),Z993,Z993⟩,⟨Z1832,(R Z6598 u64 64),Z1832,Z1832⟩,⟨(R u63 Z2789 63),(R (R Z7770 u40 40) u104 104),(R u63 Z2789 63),(R u63 Z2789 63)⟩,(R (R Z4140 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26124 ok26124)
