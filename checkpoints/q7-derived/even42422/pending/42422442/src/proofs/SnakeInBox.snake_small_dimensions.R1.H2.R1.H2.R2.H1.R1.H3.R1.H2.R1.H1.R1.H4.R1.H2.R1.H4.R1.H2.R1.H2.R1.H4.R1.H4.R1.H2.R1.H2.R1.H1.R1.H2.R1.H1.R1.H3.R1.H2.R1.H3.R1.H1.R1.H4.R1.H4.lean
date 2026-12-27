import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s33495 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 1107986671322398776) (lf 57349)) (node (lf 3154485291) (lf 8855211853688846254096) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 9298167919530025418806) (lf 128106595147973) (lf 128106595147973)) (node (lf 860233) (lf 8560181037701221892104) (lf 860233) (lf 860233))) (node (node (lf 9731907719) (lf 878307490117713936) (lf 1044953867785797712) (lf 9731907719)) (node (lf 3691405331) (lf 1134986279256768528) (lf 3691405331) (lf 3691405331)) (node (lf 62127843434513) (lf 1080987063388209230) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856913489) (lf 9076861010750892507148) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957257) (lf 954862087988478004) (lf 5435957257) (lf 5435957257)) (node (lf 466999) (lf 7379508373079091216430) (lf 466999) (lf 466999)) (node (lf 53332287348821) (lf 1130504672546062372) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986683961) (lf 9076536757075279380502) (lf 7986683961) (lf 7986683961))) (node (node (lf 761869) (lf 1135017065582231619) (lf 761869) (lf 761869)) (node (lf 140750441906360) (lf 7822284277342989189172) (lf 140750441906360) (lf 140750441906360)) (node (lf 140752589668572) (lf 1130538761970434152) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162391) (lf 1153040262869221412) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3195235) (lf 8560181070686570725444) (lf 1204363)) (node (lf 103915460010125) (lf 7527082309176361648144) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 1008911876090347584) (lf 5302231115) (lf 5302231115)) (node (lf 62129722712141) (lf 8707908112678497615880) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1155085) (lf 1080943082922860560) (lf 1108019656671526992) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 7822230229749414133804) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 1130494775062216712) (lf 1728595) (lf 1728595)) (node (lf 140753663525096) (lf 9002749776382260445198) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1220629) (lf 100061330038838) (lf 1220629) (lf 1220629)) (node (lf 1548459) (lf 9297978763947629002798) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 1130533259983028262) (lf 761939) (lf 761939)) (node (lf 1711436585662906428) (lf 9076861016248450646038) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 352291) (lf 116553870327875) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 954862082686828596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 8707493781512778776584) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 9002839861568947552294) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 8707908145663846449220) (lf 11074084997)) (node (lf 91277957943849737030778894) (lf 7379562399781945344016) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114947084) (lf 8855355999663247949896) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 7231862344203410636812) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 774698310208405636) (lf 1008900885470511148) (lf 1153052362060709992) (lf 774698310208405636)) (node (lf 9002857884217955877012) (lf 7822284272944942678060) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762089264516544363790356) (lf 1130511268005314572) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 8560036929110215540756) (lf 7852433461) (lf 7852433461))) (node (node (lf 47832446984211) (lf 107215269249088) (lf 47832446984211) (lf 47832446984211)) (node (lf 8389107765) (lf 918829986730311726) (lf 8389107765) (lf 8389107765)) (node (lf 6510321749) (lf 138001863278660) (lf 6510321749) (lf 6510321749)) (node (lf 141304224686305) (lf 7969822192339821985828) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1368103) (lf 1008922871206674499) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 7527136373262611120182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443580645) (lf 8560027915313891016712) (lf 16443580645) (lf 16443580645)) (node (lf 3522875) (lf 9002983976757023670310) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617434119) (lf 3441023) (lf 8707836089169320017990) (lf 2617434119)) (node (lf 4362461201) (lf 7822338300747308433424) (lf 4362461201) (lf 4362461201)) (node (lf 61028197556295) (lf 1080976068271784012) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960527) (lf 8560172032700990390284) (lf 7449960527) (lf 7449960527))) (node (node (lf 11745222795) (lf 95663283527726) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 954857684640317484) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 1130538755930636302) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974935) (lf 1044916484390387732) (lf 974935) (lf 974935))) (node (node (lf 12416376969) (lf 1135014321366990912) (lf 12416376969) (lf 12416376969)) (node (lf 12953575607) (lf 1080959575597432878) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 138003205521488) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 8781541981979301953572) (lf 3326211) (lf 3326211))) (node (node (lf 319497) (lf 1135030262339436640) (lf 319497) (lf 319497)) (node (lf 44535120453641) (lf 918834385313693750) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798631) (lf 7305739390291907379208) (lf 7986798631) (lf 7986798631)) (node (lf 3375437) (lf 8781532985775163473976) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 9076770962947600744504) (lf 155659)) (node (lf 15772000427) (lf 7084333429808762830864) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 900825484362317888) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 9076689871766028861448) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 110510650499205) (lf 89619861979152) (lf 140751984590928) (lf 110510650499205)) (node (lf 12282388627) (lf 6641611587432091074604) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 1080980466318360660) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194665) (lf 1153056753933271052) (lf 7584194665) (lf 7584194665))) (node (node (lf 79724123619464) (lf 1008905283517022260) (lf 79724123619464) (lf 79724123619464)) (node (lf 106115288719541) (lf 810743596210094126) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288983) (lf 1130531060825522212) (lf 6510288983) (lf 6510288983)) (node (lf 7047159865) (lf 7231952421693516349462) (lf 7047159865) (lf 7047159865))) (node (node (lf 12751913102) (lf 954875276826345539) (lf 12751913102) (lf 12751913102)) (node (lf 614467) (lf 9298023803242437673012) (lf 614467) (lf 614467)) (node (lf 876645) (lf 1130538762238869612) (lf 876645) (lf 876645)) (node (lf 3440925) (lf 9076843009546522525732) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3195245) (lf 1153030369411907652) (lf 7158066364012550996100)) (node (lf 846771849111306380) (lf 8264952072126085890064) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772262603) (lf 8265096213702441074752) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 9003074032256896827400) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217707533) (lf 1134986279256612880) (lf 9076843038133824847960) (lf 42334217707533)) (node (lf 99517816152213) (lf 9297969755648862617644) (lf 99517816152213) (lf 99517816152213)) (node (lf 7718232147) (lf 137997836746760) (lf 7718232147) (lf 7718232147)) (node (lf 16443662547) (lf 9002902898769591320590) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704425477) (lf 1080963977066709046) (lf 5704425477) (lf 5704425477)) (node (lf 2056383) (lf 7822284274044454305838) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 140754334040102) (lf 1827037) (lf 1827037)) (node (lf 141304224719069) (lf 7305658340891777351716) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1400995) (lf 13086933070) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 1135006070466002996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 7305577260705321746440) (lf 1990819) (lf 1990819)) (node (lf 3309873) (lf 8560172046994641551398) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 9076861041537218084932) (lf 13221601413)) (node (lf 855780147877691534) (lf 864770299064221712) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886822541) (lf 1080973869248528456) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 8560027917512914272268) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891447050372) (lf 1080971124496269356) (lf 9076870070726705397868) (lf 918828891447050372)) (node (lf 65424767508519) (lf 9298023798844391161900) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400518164) (lf 1130534357749841932) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664576181) (lf 828743700665794580) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10256777044238822162438) (lf 105564055715904) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559221) (lf 8855355985369596788782) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 1130534361507938372) (lf 6241820749) (lf 6241820749)) (node (lf 141304157569248) (lf 9002839860469435924516) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 100617059360903) (lf 1135023662652096579) (lf 100617059360903) (lf 100617059360903)) (node (lf 126457260597442) (lf 8265006136212335362102) (lf 126457260597442) (lf 126457260597442)) (node (lf 15906676933) (lf 1153011673687425032) (lf 15906676933) (lf 15906676933)) (node (lf 3195205) (lf 9076843010646034153510) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134560903) (lf 116561319460899) (lf 8707908146763358076998) (lf 10134560903)) (node (lf 368657) (lf 9298077826646756917264) (lf 368657) (lf 368657)) (node (lf 100949364644900102929465358) (lf 8855392030659290234956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090799) (lf 9076689873965052117004) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1140973581) (lf 1080959579020197934) (lf 1140973581) (lf 1140973581)) (node (lf 7010591510958326464662) (lf 1135001672419491884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254343) (lf 137998642053140) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798679) (lf 9003083046053221351444) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563844233) (lf 109962102161480) (lf 14563844233) (lf 14563844233)) (node (lf 1564855) (lf 9298239972726016966702) (lf 1564855) (lf 1564855)) (node (lf 6376054863) (lf 138005084799056) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 972867685371740196) (lf 3514795) (lf 3514795))) (node (node (lf 7046750217) (lf 1135039055815114819) (lf 7046750217) (lf 7046750217)) (node (lf 48933703852101) (lf 100061330128950) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257863) (lf 9076626821371245559816) (lf 15638257863) (lf 15638257863)) (node (lf 3359055) (lf 891813886658396216) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 9076861034940148318264) (lf 1138821)) (node (lf 3020251149) (lf 7822203192758487072784) (lf 3020251149) (lf 3020251149)) (node (lf 128107668906121) (lf 918839882334961728) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925227) (lf 1062924286098538504) (lf 1925227) (lf 1925227))) (node (node (lf 1006739467) (lf 954842291477438480) (lf 1108013059601662032) (lf 1006739467)) (node (lf 1482805) (lf 7822203208151649861676) (lf 1482805) (lf 1482805)) (node (lf 53331750363153) (lf 9298239993616737894484) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107241) (lf 6789140487533087719438) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731932296) (lf 1135006073083625524) (lf 9731932296) (lf 9731932296)) (node (lf 105565532897460) (lf 7084369475098456277038) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973385289) (lf 1130538757407031332) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338057388088) (lf 7305793441184017317910) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 122058542596238) (lf 1008918477656555596) (lf 122058542596238) (lf 122058542596238)) (node (lf 1663171) (lf 8265042163909842763828) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 140754334629998) (lf 1925349) (lf 1925349)) (node (lf 3178785) (lf 9076897052742051069988) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3211631) (lf 1071964470836330564) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 7379517363785671557136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 1080969471202082880) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016824881924623630630956) (lf 9076897037348888281096) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 81000834017446539126980612) (lf 819749701120606252) (lf 9076870059731589120088) (lf 81000834017446539126980612)) (node (lf 134702591025317) (lf 819749695416352812) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089987672217763986) (lf 1130534357481406472) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 16309182643) (lf 1153056754067488782) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295408787) (lf 900825483422752832) (lf 14295408787) (lf 14295408787)) (node (lf 1126004373065187498) (lf 9298023799943902789678) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1827027) (lf 1130522266074546232) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345000124) (lf 8707610890496253411364) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274414894044026257412) (lf 131952334995534) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 9298113875234985246772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 7305586267904576503816) (lf 7315726437) (lf 7315726437)) (node (lf 3522869) (lf 8560181054193896308774) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 972886377069412422) (lf 7231862348606289805445)) (node (lf 1071961176664227982) (lf 7527172381168909221904) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062962225558880396) (lf 8855392028460266979400) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298240007368016167084) (lf 7305739392490930634764) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961593089371192508422) (lf 819750800632234030) (lf 1153056760375722092) (lf 9961593089371192508422)) (node (lf 93696104730989123407855638) (lf 8265042159511796252716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510599237781) (lf 1130494775464869902) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135041812513980628) (lf 882786896194338836) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237127) (lf 1008911880586788928) (lf 1237127) (lf 1237127)) (node (lf 16980091061) (lf 1008901980485697582) (lf 16980091061) (lf 16980091061)) (node (lf 761933) (lf 138001997496390) (lf 761933) (lf 761933)) (node (lf 141303352131776) (lf 882795692287361060) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1035923583015338118) (lf 131948912230467) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 126457193447558) (lf 900819986267308086) (lf 126457193447558) (lf 126457193447558)) (node (lf 15369543845) (lf 747672310303211528) (lf 15369543845) (lf 15369543845)) (node (lf 3342661) (lf 1153052357631524902) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 783715955024183312) (lf 1153049061244076102) (lf 11208351879)) (node (lf 7583670289) (lf 1080943082922950672) (lf 7583670289) (lf 7583670289)) (node (lf 53331750412365) (lf 8855446073854818779212) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796782) (lf 1071933684510752780) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5435957263) (lf 1135002771931029550) (lf 5435957263) (lf 5435957263)) (node (lf 9076653869361651826838) (lf 9298113870836938735660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 140754333892628) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577872054) (lf 6125057705276382412822) (lf 16577872054) (lf 16577872054))) (node (node (lf 118757323341960) (lf 954873085252239432) (lf 118757323341960) (lf 118757323341960)) (node (lf 532537) (lf 819754093462863924) (lf 532537) (lf 532537)) (node (lf 1843297) (lf 1130533263338471512) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 1098968476817162276) (lf 3326217) (lf 3326217))) (node (node (lf 3825508361) (lf 6715389541134645952528) (lf 3825508361) (lf 3825508361)) (node (lf 48933166948361) (lf 954863182332723254) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 8560172030501967134728) (lf 16040911015) (lf 16040911015)) (node (lf 3211601) (lf 9002902921859335503928) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1153055657374416952) (lf 1138823)) (node (lf 59926403915789) (lf 9297942718657935556624) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 8855355995265201438784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 140746615816200) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624254603) (lf 1008895936393117712) (lf 1108015258624950352) (lf 13624254603)) (node (lf 31339638464533) (lf 7084360466799689891884) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553310987325458780586000) (lf 9298240000213807661152) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153054011731837160) (lf 7969732108252646506510) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013707411) (lf 878307492667850806) (lf 12013707411) (lf 12013707411)) (node (lf 417835) (lf 7822239238048180518958) (lf 417835) (lf 417835)) (node (lf 15101272277) (lf 1130512369261789222) (lf 15101272277) (lf 15101272277)) (node (lf 2056427) (lf 8560181045397803286550) (lf 2056427) (lf 2056427))) (node (node (lf 6510092305) (lf 1080976073842098252) (lf 6510092305) (lf 6510092305)) (node (lf 97926681115943860034904130) (lf 7822338320538517733428) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 6124949611188743929864) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 7305739406784581795878) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3457393) (lf 8560262135479863541828) (lf 4630683653)) (node (lf 3154436111) (lf 819734302790434832) (lf 3154436111) (lf 3154436111)) (node (lf 59928820162573) (lf 9298239982621621616704) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 666609716033650700) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95117487743109) (lf 918841537910636588) (lf 9003074085033454960744) (lf 95117487743109)) (node (lf 6936804533563976614036) (lf 8855256905078282829868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 1130481581190922252) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679221) (lf 738671708118220820) (lf 7852679221) (lf 7852679221))) (node (node (lf 14295670933) (lf 918841539252813888) (lf 14295670933) (lf 14295670933)) (node (lf 532541) (lf 900815588757667886) (lf 532541) (lf 532541)) (node (lf 2056403) (lf 1130537659237564472) (lf 2056403) (lf 2056403)) (node (lf 210014640652350) (lf 1153012775078117412) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1026919682631049378) (lf 138546787237955) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 43435608825863) (lf 8855446060660679245876) (lf 43435608825863) (lf 43435608825863)) (node (lf 7315693605) (lf 7231862342004387381256) (lf 7315693605) (lf 7315693605)) (node (lf 3506487) (lf 1107976775717748774) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 1098987168514834502) (lf 4764803079)) (node (lf 7583686701) (lf 8265042144118633463824) (lf 7583686701) (lf 7583686701)) (node (lf 44535523139655) (lf 8855446071655795523656) (lf 44535523139655) (lf 44535523139655)) (node (lf 9298240007367613317292) (lf 9076626823570268815372) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96216999387275) (lf 900827139535339566) (lf 96216999387275) (lf 96216999387275)) (node (lf 101717107957927) (lf 918828887755554860) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 137998239399950) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041811574325428) (lf 7969885233938512265236) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12282159239) (lf 1080969471201927232) (lf 12282159239) (lf 12282159239)) (node (lf 532543) (lf 8265096203806836424750) (lf 532543) (lf 532543)) (node (lf 16980386013) (lf 1130534361642156102) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 891802891542118436) (lf 3195139) (lf 3195139))) (node (node (lf 3825524773) (lf 1080987066810892384) (lf 3825524773) (lf 3825524773)) (node (lf 57729259987013) (lf 8855337975369133785142) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986864231) (lf 9002758780282980319240) (lf 7986864231) (lf 7986864231)) (node (lf 3260743) (lf 7305793459875714990136) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13356032135) (lf 878301992559493136) (lf 9076870049835984470086) (lf 13356032135)) (node (lf 7583834129) (lf 8855391997673941401616) (lf 7583834129) (lf 7583834129)) (node (lf 62127843434569) (lf 1135023662652096590) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 8707836057283482812428) (lf 1974385) (lf 1974385))) (node (node (lf 139277) (lf 900818892459933748) (lf 139277) (lf 139277)) (node (lf 3825655861) (lf 8855446056262632734764) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 1130531059885998102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913369) (lf 738672807629848598) (lf 7986913369) (lf 7986913369))) (node (node (lf 118759605043336) (lf 1008916274136809539) (lf 118759605043336) (lf 118759605043336)) (node (lf 1153027620231151800) (lf 8855256909476329340980) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490649) (lf 140754334449752) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244303) (lf 8707836070477622345764) (lf 3244303) (lf 3244303))) (node (node (lf 860217) (lf 774698305979777040) (lf 860217) (lf 860217)) (node (lf 57729796874249) (lf 1008906378532274230) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 9076680864566774104072) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424597) (lf 1044936275599687736) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 140749837041720) (lf 90117)) (node (lf 3020251147) (lf 9297933711458680799248) (lf 3020251147) (lf 3020251147)) (node (lf 110514274869385) (lf 7527172407557188288576) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 8707754990291166740488) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 110510650499207) (lf 900827137522073616) (lf 1062968266563715152) (lf 110510650499207)) (node (lf 12282405043) (lf 8855446040869469945872) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 1135030259721961550) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211049) (lf 1153051256375050252) (lf 7584211049) (lf 7584211049))) (node (node (lf 5435957257) (lf 954870335466537012) (lf 5435957257) (lf 5435957257)) (node (lf 4362543157) (lf 7527082325669036064814) (lf 4362543157) (lf 4362543157)) (node (lf 48934106603593) (lf 1130511269615927332) (lf 48934106603593) (lf 48934106603593)) (node (lf 7852597337) (lf 6789149499130388987926) (lf 7852597337) (lf 7852597337))) (node (node (lf 1279072875734794252) (lf 1135017070347386952) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1597507) (lf 864790090273521716) (lf 1597507) (lf 1597507)) (node (lf 140752589668568) (lf 140754334580840) (lf 140752589668568) (lf 140752589668568)) (node (lf 3277079) (lf 8707908128071660404772) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3228003) (lf 8707755023276515573828) (lf 1335435)) (node (lf 130304812884133) (lf 810727102998806544) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167996939) (lf 1080969471202017344) (lf 5167996939) (lf 5167996939)) (node (lf 68726792478797) (lf 9003056017858387312648) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5167489035) (lf 1080971122617221136) (lf 140753863868496) (lf 5167489035)) (node (lf 93091568025198314593337364) (lf 810742496698466348) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 1130504670667014152) (lf 5839167571) (lf 5839167571)) (node (lf 1990771) (lf 9076536752677232869390) (lf 1990771) (lf 1990771))) (node (node (lf 3556941843) (lf 107214598225974) (lf 3556941843) (lf 3556941843)) (node (lf 2056381) (lf 7379562416274619760686) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 1130534359494672422) (lf 761931) (lf 761931)) (node (lf 1711436585126035516) (lf 9076897045045469675542) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 417827) (lf 116561319460942) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 98961818501172) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 9002641686692668473352) (lf 1925315) (lf 1925315)) (node (lf 3457325) (lf 9076626837863919976486) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 8781695121958818873412) (lf 13221568645)) (node (lf 96218744414351) (lf 7527136352371890192400) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 9298077857433082495048) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 7305649320498383061004) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918813498284261508) (lf 1008900880973979692) (lf 9076897090125446414440) (lf 918813498284261508)) (node (lf 9002857885867424645268) (lf 864785692227010604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 137998105182220) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 9002758786880050085908) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832446984199) (lf 954868685058244672) (lf 47832446984199) (lf 47832446984199)) (node (lf 499757) (lf 7822338317239982850094) (lf 499757) (lf 499757)) (node (lf 6510321741) (lf 1130522266879852612) (lf 6510321741) (lf 6510321741)) (node (lf 141304224686273) (lf 8560118002699601379364) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 3691372583) (lf 1008922877850550356) (lf 3691372583) (lf 3691372583)) (node (lf 98531217785703672605851654) (lf 864791189248278582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 8707601867903835865096) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 9076770953051996094502) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3473791) (lf 9002983994349209714758) (lf 4764917767)) (node (lf 7583834159) (lf 918813494592765968) (lf 7583834159) (lf 7583834159)) (node (lf 61028197523471) (lf 1135019264605536332) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449927759) (lf 891789697402585100) (lf 7449927759) (lf 7449927759))) (node (node (lf 11745222791) (lf 1008901984982138926) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 94563771990060) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 140754333843470) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974903) (lf 1062930883168305172) (lf 974903) (lf 974903))) (node (node (lf 14563860617) (lf 918844280247222339) (lf 14563860617) (lf 14563860617)) (node (lf 12953575599) (lf 1135002771931185198) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 138004279394384) (lf 6510338135) (lf 6510338135)) (node (lf 3350935) (lf 9002902910864219226148) (lf 3350935) (lf 3350935))) (node (node (lf 860199) (lf 1135030259721961539) (lf 860199) (lf 860199)) (node (lf 57730333745223) (lf 8855355989767643299894) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 828737103596027912) (lf 6912794663) (lf 6912794663)) (node (lf 3391821) (lf 9002893914660080746552) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286739) (lf 3440987) (lf 9003056044246666379320) (lf 286739)) (node (lf 11745452171) (lf 7379481334988652527632) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906181) (lf 8265042170506912530496) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108541542600) (lf 1153030365385375752) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13490004101) (lf 79170072240144) (lf 1062977062656868432) (lf 13490004101)) (node (lf 16308953267) (lf 6715398563727063498796) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395921) (lf 1135023662652112980) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584194641) (lf 6051198666989325418510) (lf 7584194641) (lf 7584194641))) (node (node (lf 79724123619464) (lf 1008905279020490804) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416639157) (lf 8264952088618760306734) (lf 12416639157) (lf 12416639157)) (node (lf 5973401673) (lf 1130533259848810532) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338862825560) (lf 7305739397988488773654) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 14899396750) (lf 954875284275494988) (lf 14899396750) (lf 14899396750)) (node (lf 680003) (lf 7527172400960118521908) (lf 680003) (lf 680003)) (node (lf 876647) (lf 140754334613612) (lf 876647) (lf 876647)) (node (lf 3473693) (lf 1153049058962374692) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3244397) (lf 972885277557784644) (lf 1089541)) (node (lf 1062952877763674276) (lf 8855247882485865283600) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 8855392024062220468288) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 9076861008551869251592) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3020005381) (lf 1135014318145765392) (lf 1153049062452035672) (lf 3020005381)) (node (lf 134702322573477) (lf 7084369473998944649260) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309199059) (lf 1130522262853320712) (lf 16309199059) (lf 16309199059)) (node (lf 16443662515) (lf 9076689875064563744782) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704687637) (lf 1135007172595253302) (lf 5704687637) (lf 5704687637)) (node (lf 1466539) (lf 864786791738638382) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 1130511270958104632) (lf 1810643) (lf 1810643)) (node (lf 141304224653533) (lf 747687703466000420) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1466531) (lf 123151745400899) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 954862082821095476) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1597603) (lf 8559955857719852957704) (lf 1597603) (lf 1597603)) (node (lf 3375413) (lf 9076680881059448520742) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 1153051260133146692) (lf 11074183301)) (node (lf 1071961176664260774) (lf 8265006115321614434320) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306960629901) (lf 1135017065582280776) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590573) (lf 9002749775282748817420) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891648401540) (lf 1135001675037114412) (lf 1153052362329145452) (lf 918828891648401540)) (node (lf 65424767508503) (lf 7527172396562072010796) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307530437) (lf 1130537656284774412) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461525) (lf 8560117993903508357140) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1252047979033059334) (lf 105558888177728) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 12953559213) (lf 9298077843139431333934) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 1130537660042870852) (lf 8389369941) (lf 8389369941)) (node (lf 141304157569216) (lf 9076626836764408348708) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 127005875364007) (lf 1135023667417153620) (lf 127005875364007) (lf 127005875364007)) (node (lf 109964519030918) (lf 8855301946572114755638) (lf 109964519030918) (lf 109964519030918)) (node (lf 15906676901) (lf 6789149491433807593480) (lf 15906676901) (lf 15906676901)) (node (lf 3227973) (lf 1153049059096592422) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208302727) (lf 123158389325859) (lf 8781695123058330501190) (lf 11208302727)) (node (lf 925741) (lf 954842291477528592) (lf 925741) (lf 925741)) (node (lf 100949364644900102929432590) (lf 9298113888429124780108) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192058031) (lf 972854491232206860) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44531361898509) (lf 1080959575597277230) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925158) (lf 954857684774584364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 1130531059751780372) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 9076870022348193775636) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139157) (lf 109956397858883) (lf 14564139157) (lf 14564139157)) (node (lf 1564847) (lf 7084369478396991160372) (lf 1564847) (lf 1564847)) (node (lf 778327) (lf 138005219033168) (lf 778327) (lf 778327)) (node (lf 3547567) (lf 1044925280483409956) (lf 3547567) (lf 3547567))) (node (node (lf 466981) (lf 1135039060579942512) (lf 466981) (lf 466981)) (node (lf 57729796874309) (lf 1008906378532208694) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 7305793433487435923464) (lf 15638257831) (lf 15638257831)) (node (lf 3408207) (lf 7969885253729721565240) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 9076870042139403075640) (lf 1204357)) (node (lf 3020201997) (lf 783705505771405328) (lf 3020201997) (lf 3020201997)) (node (lf 1044953874296258756) (lf 7822338327135587500096) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449976939) (lf 1071931485487497224) (lf 7449976939) (lf 7449976939))) (node (node (lf 9814001136676590682123) (lf 954870333050617872) (lf 140753058463824) (lf 9814001136676590682123)) (node (lf 31339638579221) (lf 783720898934194220) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843385361) (lf 1080987063388209238) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363565) (lf 7231862345302922264590) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1204243) (lf 1135014320561684532) (lf 1204243) (lf 1204243)) (node (lf 516157) (lf 7379517380278345973806) (lf 516157) (lf 516157)) (node (lf 6510288969) (lf 140754334023716) (lf 6510288969) (lf 6510288969)) (node (lf 1693417238545760312) (lf 882787995705966614) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 532497) (lf 1008918473160097859) (lf 532497) (lf 532497)) (node (lf 1728707) (lf 8855337974269622157364) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 1130538762775740532) (lf 1990885) (lf 1990885)) (node (lf 3211553) (lf 1153055656032239652) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3244399) (lf 1098986069003206724) (lf 4630585349)) (node (lf 1062952877763625100) (lf 7527091316375616405520) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388921869) (lf 1135012667535835200) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016382146554406048989228) (lf 1153056753664835592) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95117487743115) (lf 864785697394393132) (lf 9076897081329353392216) (lf 95117487743115)) (node (lf 134702591025301) (lf 7822239236948668891180) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 1130537656016338952) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 6789140490831622602772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136283283) (lf 900827140743299136) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548349) (lf 7527172397661583638574) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 1130531062167699512) (lf 1827019) (lf 1827019)) (node (lf 9445872513899808129212) (lf 8781397866791225835556) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99517413499013) (lf 131948912164931) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 1008905279020646452) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 675614716265152520) (lf 7047258181) (lf 7047258181)) (node (lf 3359031) (lf 9076689888258703278118) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3441021) (lf 1044943972181082182) (lf 1105927)) (node (lf 385069) (lf 900799095546380304) (lf 385069) (lf 385069)) (node (lf 1062970472097464460) (lf 9298113886230101524552) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8855504637150434525356) (lf 828739302619283468) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 81605370723237347941498886) (lf 864786796906020910) (lf 9076897093423981297774) (lf 81605370723237347941498886)) (node (lf 93696104703966975552176150) (lf 8855337969871575646252) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771141) (lf 1130504671069667342) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513980596) (lf 8560172037099036901396) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1499287) (lf 1008911876090257472) (lf 1499287) (lf 1499287)) (node (lf 16980091053) (lf 1080959575597367342) (lf 16980091053) (lf 16980091053)) (node (lf 1024093) (lf 1130522267014070342) (lf 1024093) (lf 1024093)) (node (lf 1157563658807279808) (lf 7969876235535350530084) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1035927981061849222) (lf 138549404860502) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 7822320307239519846454) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 7969741112153366380552) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 9076897053841562697766) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 878297594512916496) (lf 9003074066341757288518) (lf 13355835527)) (node (lf 532497) (lf 1134986279256702992) (lf 532497) (lf 532497)) (node (lf 62127843434573) (lf 9298167931624653324364) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957436268718) (lf 1098955282677628940) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 5435957263) (lf 1135014320159031342) (lf 5435957263) (lf 5435957263)) (node (lf 9076653868811560468630) (lf 1008900880974135340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 1130493676490096662) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805928259766) (lf 6789140491931134230550) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118759605059732) (lf 109962102227016) (lf 118759605059732) (lf 118759605059732)) (node (lf 141300197744825) (lf 7822239241346715402292) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510338129) (lf 1130534362850115672) (lf 6510338129) (lf 6510338129)) (node (lf 3358987) (lf 1107975676206120996) (lf 3358987) (lf 3358987))) (node (node (lf 7046897701) (lf 7084324422609508073488) (lf 7046897701) (lf 7046897701)) (node (lf 57729259970569) (lf 8265096208204882935862) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 8707745983091911983112) (lf 16577781959) (lf 16577781959)) (node (lf 3244369) (lf 9076689898154307928120) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1153056756886061112) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 6715425569931664982032) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044953874296258696) (lf 9298077853035035983936) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943819) (lf 8560262102494514708488) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 1008885487811190800) (lf 140753326932048) (lf 11476787339)) (node (lf 64325255864357) (lf 7379508371979579588652) (lf 64325255864357) (lf 64325255864357)) (node (lf 101553901283135817486237712) (lf 1130480481410842632) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507124990184) (lf 8560027918612425900046) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14161207443) (lf 900819985864613942) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371881738282) (lf 819750795464851502) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 14564368585) (lf 137999850012710) (lf 14564368585) (lf 14564368585)) (node (lf 2072701) (lf 8707754997987748134934) (lf 2072701) (lf 2072701))) (node (node (lf 158336117374992) (lf 1135019267223158860) (lf 158336117374992) (lf 158336117374992)) (node (lf 97926090784102505085681668) (lf 918833285802065972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 630578719991365640) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 7969822193439333613606) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 8781623064364780814404) (lf 4630814725)) (node (lf 7449468967) (lf 8264961079325340647440) (lf 7449468967) (lf 7449468967)) (node (lf 59928551661581) (lf 918844280381472840) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 9076464693983683182604) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112709673787525) (lf 107213927071788) (lf 9076861061328427384936) (lf 112709673787525)) (node (lf 9002857885867424759972) (lf 7379562415175108132908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610133) (lf 1130484879725854732) (lf 64327403610133) (lf 64327403610133)) (node (lf 64329148440629) (lf 7969732111551181389844) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 117110136283269) (lf 105558351282211) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389140541) (lf 8265042160611307880494) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 1130538758749208632) (lf 2056395) (lf 2056395)) (node (lf 210014640521278) (lf 7231952429390097743908) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1026915284114751620) (lf 138551552344142) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687948871) (lf 9298167918430513791028) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564549) (lf 7305649318299359805448) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 140748629082150) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543626759) (lf 3359103) (lf 1107994367903793222) (lf 1543626759)) (node (lf 532527) (lf 8855337954478412857360) (lf 532527) (lf 532527)) (node (lf 61028331806791) (lf 9298167929425630068808) (lf 61028331806791) (lf 61028331806791)) (node (lf 1957999) (lf 1153022669072302092) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 95662746656814) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957911) (lf 8265060173910305767468) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406084) (lf 1130531059349127182) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 8560181044298291658772) (lf 2023543) (lf 2023543))) (node (node (lf 10134659209) (lf 1080971125838446656) (lf 10134659209) (lf 10134659209)) (node (lf 4228309039) (lf 8855392014166615818286) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 1130537660177088582) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 7969885242734605287460) (lf 3219847) (lf 3219847))) (node (node (lf 2617548809) (lf 1080987063388209219) (lf 2617548809) (lf 2617548809)) (node (lf 40136939708425) (lf 9298059833138968330294) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 9076545756577952743432) (lf 7449927751) (lf 7449927751)) (node (lf 3293511) (lf 882806687403638840) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 864770297587589136) (lf 9076897071433748742214) (lf 1122313)) (node (lf 11216124835161132335120) (lf 9298113855443775946768) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 44535523123217) (lf 123151745466446) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856946281) (lf 9002983962463372509196) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5435957261) (lf 900827139937992756) (lf 5435957261) (lf 5435957261)) (node (lf 3825655861) (lf 9298167914032467279916) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215052822) (lf 1130534358420930582) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913337) (lf 7969732112650693017622) (lf 7986913337) (lf 7986913337))) (node (node (lf 172045) (lf 1008916280780783688) (lf 172045) (lf 172045)) (node (lf 1153027620231151800) (lf 7379562419573154644020) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345474265) (lf 1130533264412213352) (lf 141302345474265) (lf 141302345474265)) (node (lf 3260687) (lf 8781623046772594769956) (lf 3260687) (lf 3260687))) (node (node (lf 860169) (lf 7822194185559232315408) (lf 860169) (lf 860169)) (node (lf 57730333745161) (lf 1080963973643943990) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 1153029265873731592) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 1062950674377605176) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 8560262128882793775160) (lf 155653)) (node (lf 11745468587) (lf 6641611572038928285712) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906183) (lf 900825483825446976) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110461640) (lf 8781541966586139164680) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13490004103) (lf 918813493921603600) (lf 1098997064119550032) (lf 13490004103)) (node (lf 12148170899) (lf 9298167898639304491024) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 1135039055815114830) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211025) (lf 9003083041655174840332) (lf 7584211025) (lf 7584211025))) (node (node (lf 663569) (lf 98966985949236) (lf 663569) (lf 663569)) (node (lf 466997) (lf 810743595673223214) (lf 466997) (lf 466997)) (node (lf 5973401685) (lf 1130512369127571492) (lf 5973401685) (lf 5973401685)) (node (lf 7852597305) (lf 7305658333195195957270) (lf 7852597305) (lf 7852597305))) (node (node (lf 12819030159) (lf 112155421147203) (lf 12819030159) (lf 12819030159)) (node (lf 565315) (lf 8265006135112823734324) (lf 565315) (lf 565315)) (node (lf 140752589652184) (lf 1130534364192292972) (lf 140752589652184) (lf 140752589652184)) (node (lf 3375389) (lf 8781695104366632828964) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3309923) (lf 9002902928456405270596) (lf 1597579)) (node (lf 130303739076749) (lf 7822230214356251344912) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181295691) (lf 1135012667535769664) (lf 7181295691) (lf 7181295691)) (node (lf 62129722662989) (lf 9076842994153359736840) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 3020038157) (lf 1134986279256350736) (lf 140753998102608) (lf 3020038157)) (node (lf 93091568025198314593222676) (lf 8264952087519248678956) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7718215763) (lf 1130511267736879112) (lf 7718215763) (lf 7718215763)) (node (lf 7986913395) (lf 1153012773601722382) (lf 7986913395) (lf 7986913395))) (node (node (lf 5704425491) (lf 1008906378532118582) (lf 5704425491) (lf 5704425491)) (node (lf 1564851) (lf 7527136368864564609070) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 1130537658029604902) (lf 680011) (lf 680011)) (node (lf 14020088509751603462204) (lf 6789149506826970382372) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1351843) (lf 10939449422) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 1008905279020580916) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 9076428662987640897544) (lf 1925283) (lf 1925283)) (node (lf 3457327) (lf 882796791798988838) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 9003056050843736145988) (lf 10000375941)) (node (lf 131404458746023) (lf 864770298527350800) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871693) (lf 109956934778952) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091565) (lf 738667310071709708) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7527046280383705464964) (lf 1008913530458210348) (lf 1153055660595642472) (lf 7527046280383705464964)) (node (lf 1499191) (lf 8265006130714777223212) (lf 1499191) (lf 1499191)) (node (lf 102762974708232082422267924) (lf 1130522263121756172) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 64328208916533) (lf 7231952420594004721684) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1252030384766599174) (lf 954868679756505152) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 8389107757) (lf 918829987267182638) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 1130531062973005892) (lf 8389402717) (lf 8389402717)) (node (lf 141304224555201) (lf 8707691955289546227748) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6912663591) (lf 1080980466318344259) (lf 6912663591) (lf 6912663591)) (node (lf 98531217821732469624815622) (lf 7822284278442500816950) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 9002749773083725561864) (lf 15638241445) (lf 15638241445)) (node (lf 3547567) (lf 8707908129171172032550) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 9076770970644182138950) (lf 4765048839)) (node (lf 7583686673) (lf 8265060158517142978576) (lf 7583686673) (lf 7583686673)) (node (lf 100949364644900102929465414) (lf 954875276960628812) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449731119) (lf 7969885229540465754124) (lf 7449731119) (lf 7449731119))) (node (node (lf 783705509597364358) (lf 1008901980485607470) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135801968418983) (lf 1008900880974069804) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834291348) (lf 1130494775867523092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798679) (lf 1098959680724140052) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139159) (lf 918844288233209928) (lf 14564139159) (lf 14564139159)) (node (lf 1581247) (lf 8855446057362144362542) (lf 1581247) (lf 1581247)) (node (lf 6510338127) (lf 138004547862608) (lf 6510338127) (lf 6510338127)) (node (lf 3449251) (lf 9076689887159191650340) (lf 3449251) (lf 3449251))) (node (node (lf 3825524745) (lf 1135030264486920288) (lf 3825524745) (lf 3825524745)) (node (lf 48933166964745) (lf 9298077847537477845046) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 8560117987306438590472) (lf 16040927463) (lf 16040927463)) (node (lf 3457357) (lf 9076680890955053170744) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 9076843020541638803512) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 7527055287578597376016) (lf 15772016811) (lf 15772016811)) (node (lf 119310502109321) (lf 8855337980866691924032) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957033582792) (lf 972852292208951304) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13490069641) (lf 107212048023568) (lf 1071984262045827152) (lf 13490069641)) (node (lf 16308920467) (lf 7084333445201925619756) (lf 16308920467) (lf 16308920467)) (node (lf 62127843418129) (lf 8855446078252865290324) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584161873) (lf 6051207674188580175886) (lf 7584161873) (lf 7584161873))) (node (node (lf 9731948684) (lf 1008913530995081268) (lf 9731948684) (lf 9731948684)) (node (lf 12953526455) (lf 8855247898978539700270) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 1130534359360454692) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693418338862825528) (lf 828744800177422358) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 14899724438) (lf 112155958018115) (lf 14899724438) (lf 14899724438)) (node (lf 1614019) (lf 900818886755680308) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 1130537662861443182) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 9076861023945032040484) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3309933) (lf 1044942872669454404) (lf 872488965)) (node (lf 1062944631225090188) (lf 9297969740255699828752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1053954476615417994) (lf 9298113881832055013440) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792429613) (lf 1153051256106614792) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5167489029) (lf 783720904101576748) (lf 8781713147352444665944) (lf 5167489029)) (node (lf 134702322573461) (lf 7379517379178834346028) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916691) (lf 1130531058946473992) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 9076861011850404134926) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981059645083369476) (lf 1135007169977540662) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056371) (lf 8265006131814288850990) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 1130512370469748792) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131228) (lf 7969741127546529169444) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351717) (lf 123158389325902) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 8265096207105371308084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 8707529810309797806088) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391797) (lf 891803991053746214) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 1153055658179723332) (lf 13221666949)) (node (lf 1071952929991475342) (lf 8855301925681393827856) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062970472097464516) (lf 954873077937373256) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127393965) (lf 747674509326467084) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171471) (lf 1135014320024813612) (lf 9076897092324469669996) (lf 1171471)) (node (lf 65424633159703) (lf 7822320301741961707564) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530389) (lf 1130538755796418572) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664461493) (lf 1153022669609173012) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237139) (lf 107215269314624) (lf 1237139) (lf 1237139)) (node (lf 16980123837) (lf 954858784151945262) (lf 16980123837) (lf 16980123837)) (node (lf 761941) (lf 1130538759554515012) (lf 761941) (lf 761941)) (node (lf 141304157438144) (lf 1153022670682914852) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 819750800901554310) (lf 123151745466435) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035937878814244998) (lf 9298023804341949300790) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 7231871349203642138632) (lf 16443547845) (lf 16443547845)) (node (lf 3260741) (lf 9076861025044543668262) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355786375) (lf 774708755769425936) (lf 9003056051943247773766) (lf 13355786375)) (node (lf 4362444817) (lf 79170609201168) (lf 4362444817) (lf 4362444817)) (node (lf 100949364644899552838074382) (lf 1080976068271849548) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131957436268774) (lf 1044912086343876620) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1140973577) (lf 1080971124630487086) (lf 1140973577) (lf 1140973577)) (node (lf 9076653869361651925142) (lf 8265096202707324796972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254295) (lf 1130533258775068692) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577872102) (lf 9076897043945958047764) (lf 16577872102) (lf 16577872102))) (node (node (lf 14564139145) (lf 109964249645128) (lf 14564139145) (lf 14564139145)) (node (lf 1581121) (lf 7379517383576880857140) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 17181925456) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 1062939679261327396) (lf 3178761) (lf 3178761))) (node (node (lf 303113) (lf 6420241635954756255760) (lf 303113) (lf 303113)) (node (lf 44535120437257) (lf 1080963973643878454) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 882780299124572168) (lf 16577847527) (lf 16577847527)) (node (lf 3457359) (lf 8560181064089500958776) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1153052358839484472) (lf 1335429)) (node (lf 7315234853) (lf 8264925050528321617936) (lf 7315234853) (lf 7315234853)) (node (lf 972888033719779464) (lf 918839882871832640) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315742763) (lf 1098953083654373384) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 79170609111056) (lf 1071986461069115472) (lf 9597722763)) (node (lf 29140480991253) (lf 8264925065921484406828) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192721) (lf 1135030259721961558) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363561) (lf 7305649321597894688782) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1543675923) (lf 864791194952532022) (lf 1543675923) (lf 1543675923)) (node (lf 516147) (lf 7527091332868290822190) (lf 516147) (lf 516147)) (node (lf 12691792317210438565960) (lf 1130504672680280102) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2072827) (lf 9076680872263355498518) (lf 2072827) (lf 2072827))) (node (node (lf 794641) (lf 1008918479804039244) (lf 794641) (lf 794641)) (node (lf 1613893) (lf 9298059832039456702516) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 140754334679156) (lf 1876163) (lf 1876163)) (node (lf 3244321) (lf 1153056755543883812) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1107993268392165444) (lf 1409392645)) (node (lf 1433647) (lf 819734302253563920) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 8855446067257749012544) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 6051171644292049518604) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112709673787531) (lf 900814494413422636) (lf 1153055659521900632) (lf 112709673787531)) (node (lf 134702859460773) (lf 819749695953223724) (lf 134702859460773) (lf 134702859460773)) (node (lf 48933972369477) (lf 1130538755527983112) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 7231862348601457147924) (lf 2007157) (lf 2007157))) (node (node (lf 12147925125) (lf 918839888039215168) (lf 12147925125) (lf 12147925125)) (node (lf 4362575925) (lf 900815588220796974) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 1130533261190987832) (lf 2056415) (lf 2056415)) (node (lf 9335178535360133824700) (lf 9002758795676143108132) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229502117) (lf 131954482479182) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 1080962874132316212) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852630117) (lf 6125057697579801018376) (lf 7852630117) (lf 7852630117)) (node (lf 3408183) (lf 972868784883367974) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1543577607) (lf 3473789) (lf 1062958370958999622) (lf 1543577607)) (node (lf 4362461229) (lf 7822320286348798918672) (lf 4362461229) (lf 4362461229)) (node (lf 8707854107422429315212) (lf 1008916274136924232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368015970476) (lf 7969822179145682452492) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9961593105863934074886) (lf 864786790463569966) (lf 1153056760509939822) (lf 9961593105863934074886)) (node (lf 93696104730989123407757334) (lf 918828887218683948) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307415701) (lf 1130511268139532302) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513849524) (lf 9076680871163843870740) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12282159239) (lf 1008913531800387648) (lf 12282159239) (lf 12282159239)) (node (lf 4362592311) (lf 1135002771931119662) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 1130531063107223622) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 8560172045895129923620) (lf 3162371) (lf 3162371))) (node (node (lf 8486322024707295297670) (lf 138546787303491) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 900819986804178998) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 8560036922513145774088) (lf 7047274567) (lf 7047274567)) (node (lf 3211591) (lf 1153055656166457382) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 810737552788455440) (lf 9076861042636729712710) (lf 11208417415)) (node (lf 925761) (lf 954842291611795472) (lf 925761) (lf 925761)) (node (lf 44535523155985) (lf 116554004594766) (lf 44535523155985) (lf 44535523155985)) (node (lf 131957436235950) (lf 1107962482066587660) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1140957193) (lf 819754099167117364) (lf 1140957193) (lf 1140957193)) (node (lf 1515577) (lf 1080958476085805100) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 1130511268676403222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577773750) (lf 7231862349700968775702) (lf 16577773750) (lf 16577773750))) (node (node (lf 972878684649324680) (lf 109956934729795) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 141300197728441) (lf 819754093999734836) (lf 141300197728441) (lf 141300197728441)) (node (lf 6510288977) (lf 1130537661385048152) (lf 6510288977) (lf 6510288977)) (node (lf 3195149) (lf 140748494864420) (lf 3195149) (lf 3195149))) (node (node (lf 7046733833) (lf 7379472327789397770256) (lf 7046733833) (lf 7046733833)) (node (lf 57730333810761) (lf 8855392018564662329398) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781927) (lf 8781532959386884407304) (lf 16577781927) (lf 16577781927)) (node (lf 3375445) (lf 1153030368606601272) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 891820483728162884) (lf 1335431)) (node (lf 130303739125925) (lf 7084360451406527102992) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296242312) (lf 954868679756595264) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9224444023324234301610) (lf 8707836055084459556872) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 1008913528579162128) (lf 1108016358136594512) (lf 13624270987)) (node (lf 64325255864341) (lf 7527082324569524437036) (lf 64325255864341) (lf 64325255864341)) (node (lf 101553901350691461298454544) (lf 1130481580922486792) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140753663541484) (lf 8707601871202370748430) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161436819) (lf 100060793167926) (lf 14161436819) (lf 14161436819)) (node (lf 1564861) (lf 8264961095818015064110) (lf 1564861) (lf 1564861)) (node (lf 15101272265) (lf 1130522264866586662) (lf 15101272265) (lf 15101272265)) (node (lf 1711436585663037532) (lf 8560262110191096102934) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 303139) (lf 1135019264605519939) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 8855355988668131672116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 7969624018563054534664) (lf 1892547) (lf 1892547)) (node (lf 3260711) (lf 8560118003799113007142) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9002983993249698086980) (lf 9463472261)) (node (lf 7449468943) (lf 8855256889685120040976) (lf 7449468943) (lf 7449468943)) (node (lf 100344827939109294114947140) (lf 7822338331533634011208) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091621) (lf 6051207673089068548108) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112711552868493) (lf 94568939438124) (lf 1153051262549065832) (lf 112711552868493)) (node (lf 9002857885867424759956) (lf 7527136367765052981292) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 1130494775330652172) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 8560027921910960783380) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087049461892) (lf 105564055650368) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074925) (lf 8855337970971087274030) (lf 4094074925) (lf 4094074925)) (node (lf 1126021967398977738) (lf 140754334187576) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 210014103650366) (lf 7305739405685070168100) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1026919682161262724) (lf 116554004594755) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 47834057990151) (lf 9298239976024551850036) (lf 47834057990151) (lf 47834057990151)) (node (lf 6778560549) (lf 738665111048454152) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 8560262118987189125158) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 140750776565830) (lf 2617368583)) (node (lf 385041) (lf 9298059812248247402512) (lf 385041) (lf 385041)) (node (lf 44535523106831) (lf 954875276826361932) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 7305793435686459179020) (lf 7584211023) (lf 7584211023))) (node (node (lf 96216999387271) (lf 107214061289518) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015777091751) (lf 8855355984270085161004) (lf 105015777091751) (lf 105015777091751)) (node (lf 8117540287063797563540) (lf 1130534357884059662) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974963) (lf 8707754996888236507156) (lf 974963) (lf 974963))) (node (node (lf 12416376981) (lf 1135012670153392192) (lf 12416376981) (lf 12416376981)) (node (lf 516151) (lf 9298113871936450363438) (lf 516151) (lf 516151)) (node (lf 16980353237) (lf 1130538759688732742) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 8560181053094384680996) (lf 3260675) (lf 3260675))) (node (node (lf 7046750245) (lf 1080987068958376032) (lf 7046750245) (lf 7046750245)) (node (lf 48933703852103) (lf 918834384776822838) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927719) (lf 1153012773199069192) (lf 7449927719) (lf 7449927719)) (node (lf 3342663) (lf 7969876246530466807864) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4899086345) (lf 864780748316999696) (lf 1153055658313941062) (lf 4899086345)) (node (lf 1466419) (lf 1008885487811346448) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 131948912230478) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 9076770938758344933388) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5435957261) (lf 918833290969448500) (lf 5435957261) (lf 5435957261)) (node (lf 4362543159) (lf 6715425586424339398702) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038389123694614) (lf 140754333909014) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986815065) (lf 8560027923010472411158) (lf 7986815065) (lf 7986815065))) (node (node (lf 499733) (lf 1080973869248479299) (lf 499733) (lf 499733)) (node (lf 140750441922748) (lf 7527136372163099492404) (lf 140750441922748) (lf 140750441922748)) (node (lf 123709958095064) (lf 1130534363923857512) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195157) (lf 9002983975657512042532) (lf 3195157) (lf 3195157))) (node (node (lf 7046897673) (lf 774698306516647952) (lf 7046897673) (lf 7046897673)) (node (lf 99135754527527676485877768) (lf 1135007169977696310) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7584161865) (lf 891787498379329544) (lf 7584161865) (lf 7584161865)) (node (lf 3359063) (lf 1071957873766563896) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 9002983986652628320312) (lf 90119)) (node (lf 11611234443) (lf 6715398548333900709904) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125705) (lf 7822320312737077985344) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957033582820) (lf 9002902895471056437256) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9731907717) (lf 918841536031588368) (lf 1108004263508508752) (lf 9731907717)) (node (lf 16308936883) (lf 9298239956233342550032) (lf 16308936883) (lf 16308936883)) (node (lf 44535388905489) (lf 1008922871206690900) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722695761) (lf 9076870017950147264524) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79724190736521) (lf 107214464008244) (lf 79724190736521) (lf 79724190736521)) (node (lf 532537) (lf 7822230230848925761582) (lf 532537) (lf 532537)) (node (lf 53332287348809) (lf 1130522264732368932) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852466233) (lf 8560036930209727168534) (lf 7852466233) (lf 7852466233))) (node (node (lf 14966513807) (lf 112163272900684) (lf 14966513807) (lf 14966513807)) (node (lf 581699) (lf 8855301945472603127860) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1130537662727225452) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 9003056033251550101540) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3342691) (lf 9076689904751377694788) (lf 1597587)) (node (lf 130304812884109) (lf 810727103535677456) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302214667) (lf 954868679890862144) (lf 5302214667) (lf 5302214667)) (node (lf 68727060930637) (lf 1153049057083326472) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5167521805) (lf 1134996725959720976) (lf 9003056061838852423768) (lf 5167521805)) (node (lf 134702591025331) (lf 8855247897879028072492) (lf 134702591025331) (lf 134702591025331)) (node (lf 5704933395) (lf 1130512367248523272) (lf 5704933395) (lf 5704933395)) (node (lf 16577896691) (lf 9076680867865308987406) (lf 16577896691) (lf 16577896691))) (node (node (lf 3556941829) (lf 1008913531129298998) (lf 3556941829) (lf 3556941829)) (node (lf 1564843) (lf 864786791201767470) (lf 1564843) (lf 1564843)) (node (lf 1558297154291384394) (lf 1130538757541249062) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 141304224719085) (lf 7231871364596804927524) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368227) (lf 5772001347) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 1080962874132250676) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 9076437670186895654920) (lf 1990851) (lf 1990851)) (node (lf 3244337) (lf 7969876236634862157862) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 9076843027138708570180) (lf 11074117765)) (node (lf 131403384938639) (lf 7822284257551779889168) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 1008916274136858696) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 7969732107153134878732) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828891648401546) (lf 1080958479508570156) (lf 1153056760107286632) (lf 918828891648401546)) (node (lf 31339772698647) (lf 8855301941074556616748) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726246480931749908) (lf 1130531059214909452) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664576213) (lf 7305739396888977145876) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1252047976952643590) (lf 954870336271843392) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1024061) (lf 8265060175009817395246) (lf 1024061) (lf 1024061)) (node (lf 794717) (lf 1130533261996294212) (lf 794717) (lf 794717)) (node (lf 141303419248833) (lf 8781478931584518651940) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 88859811120685952352403462) (lf 1135023665269669972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 864791189785149494) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443613413) (lf 9076536749378697986056) (lf 16443613413) (lf 16443613413)) (node (lf 3178821) (lf 9003056034351061729318) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 1153040265150922822) (lf 9597689991)) (node (lf 532525) (lf 8855355968876922372112) (lf 532525) (lf 532525)) (node (lf 100948774286038799349235726) (lf 8265096220299510841420) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110620845065368920025317422) (lf 8707754992490189996044) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187857) (lf 1008913530592428078) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 1080958476085739564) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587207) (lf 1130511268542185492) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 9076861015148939018260) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416360585) (lf 109956397858851) (lf 12416360585) (lf 12416360585)) (node (lf 12819292335) (lf 9298167915131978907694) (lf 12819292335) (lf 12819292335)) (node (lf 794719) (lf 138004682096720) (lf 794719) (lf 794719)) (node (lf 3482023) (lf 1153030367264423972) (lf 3482023) (lf 3482023))) (node (node (lf 7046897703) (lf 1135039058432458864) (lf 7046897703) (lf 7046897703)) (node (lf 57729259986953) (lf 954863182198456374) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 8707691939896383438856) (lf 16577798375) (lf 16577798375)) (node (lf 3490125) (lf 1153029269094957112) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1153049060304551992) (lf 1106053)) (node (lf 1417261) (lf 783705505234534416) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 9298059838636526469184) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033566408) (lf 1044909887320621064) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 900799099506311300) (lf 954852740864573456) (lf 1099005860212703312) (lf 900799099506311300)) (node (lf 8929043885775664726162) (lf 783720898397323308) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192777) (lf 9298167936022699835476) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 6125057700878335901710) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731948680) (lf 1080962877555081268) (lf 9731948680) (lf 9731948680)) (node (lf 12953526453) (lf 9297969756748374245422) (lf 12953526453) (lf 12953526453)) (node (lf 6510288981) (lf 1130537657895387172) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338862694456) (lf 8560117995003019984918) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14899724430) (lf 112163272966220) (lf 14899724430) (lf 14899724430)) (node (lf 1630403) (lf 7822320306140008218676) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 1130538762373087342) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 9076870031144286797860) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3342701) (lf 1062957271447371844) (lf 1409359877)) (node (lf 1062952877763674252) (lf 7084369458605781860368) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679437) (lf 1008911876090413120) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 9076870015751124008968) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5167751181) (lf 810742501865848876) (lf 9076861052532334362712) (lf 5167751181)) (node (lf 101716973625493) (lf 7527091331768779194412) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309182611) (lf 1130533257969762312) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 1153052356020912142) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147925139) (lf 900825489529700416) (lf 12147925139) (lf 12147925139)) (node (lf 2056363) (lf 8855301942174068244526) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 138001057972280) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345131196) (lf 8560036937906308562980) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3557138469) (lf 131948912164899) (lf 3557138469) (lf 3557138469)) (node (lf 8412670170696942895236) (lf 8855392017465150701620) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 7231799291609604079624) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 7969885243834116915238) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 1153056757691367492) (lf 13221798021)) (node (lf 1071961176664260750) (lf 9298023783451228373008) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 990904631520952460) (lf 8265096218100487585864) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007368016167116) (lf 8560036924712169029644) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961448974183116652550) (lf 810743601377476654) (lf 1153055660864077932) (lf 9961448974183116652550)) (node (lf 93696104730989123407855654) (lf 900814489246040108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 140754333827084) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664330421) (lf 7305793440084505690132) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282159251) (lf 1008911876090232867) (lf 12282159251) (lf 12282159251)) (node (lf 12685058221) (lf 95663283617838) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 140754334285892) (lf 8389369933) (lf 8389369933)) (node (lf 1157563658807279808) (lf 7305793448880598712356) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1035927981531652258) (lf 123158389325910) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035937878814244998) (lf 7527172402059630149686) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547813) (lf 7305658325498614562824) (lf 16443547813) (lf 16443547813)) (node (lf 3293509) (lf 9076870032243798425638) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134610055) (lf 878296495001272336) (lf 9076843028238220197958) (lf 10134610055)) (node (lf 7583834157) (lf 1008885487811280912) (lf 7583834157) (lf 7583834157)) (node (lf 44535523156041) (lf 1135019264605601868) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080995317913796782) (lf 1062926485121794060) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 139279) (lf 1135002774548742190) (lf 139279) (lf 139279)) (node (lf 9076626847213796245654) (lf 8855392013067104190508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003847) (lf 1130534358286712852) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805928259766) (lf 1153056754470141972) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 101165137297544) (lf 954873077803057219) (lf 101165137297544) (lf 101165137297544)) (node (lf 532543) (lf 7527091336166825705524) (lf 532543) (lf 532543)) (node (lf 1843423) (lf 1130531064315183192) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 1071946878650286116) (lf 3211529) (lf 3211529))) (node (node (lf 860197) (lf 6641602564839673528336) (lf 860197) (lf 860197)) (node (lf 57730333745221) (lf 1135007169977630774) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 7969876220142187741192) (lf 16040911047) (lf 16040911047)) (node (lf 3178833) (lf 8707755016679445807160) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 9076897063737167347768) (lf 1597573)) (node (lf 7315234829) (lf 8855220860888101011472) (lf 7315234829) (lf 7315234829)) (node (lf 1044945627757707400) (lf 8265060184905422045248) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040960235) (lf 1107960283043332104) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 107212048089104) (lf 1099008059235991632) (lf 11476770955)) (node (lf 64324987412501) (lf 8855220876281263800364) (lf 64324987412501) (lf 64324987412501)) (node (lf 101553901350691461298487368) (lf 1135039055815114838) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 141303419347177) (lf 738668409583337486) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10134659219) (lf 864791188510081078) (lf 10134659219) (lf 10134659219)) (node (lf 516139) (lf 819750794927980590) (lf 516139) (lf 516139)) (node (lf 123709622493385) (lf 1130511269750145062) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056435) (lf 891795194960723990) (lf 2056435) (lf 2056435))) (node (node (lf 794689) (lf 1080976068271767619) (lf 794689) (lf 794689)) (node (lf 46734412161093) (lf 918833285265195060) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 140754334695542) (lf 1876131) (lf 1876131)) (node (lf 3277089) (lf 7231952430489609371686) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 140750642348100) (lf 4630618117)) (node (lf 3154468903) (lf 7822239221555506102288) (lf 3154468903) (lf 3154468903)) (node (lf 44535388872717) (lf 9298167925027583557696) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 639588118269378572) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552835723) (lf 900827139401121836) (lf 1153056759033544792) (lf 112711552835723)) (node (lf 134702322458773) (lf 8264961094718503436332) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610181) (lf 140754333794312) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389566579) (lf 7305649324896429572116) (lf 8389566579) (lf 8389566579))) (node (node (lf 14295408773) (lf 918839882200670272) (lf 14295408773) (lf 14295408773)) (node (lf 4362575917) (lf 7822320302841473335342) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 1130534360702631992) (lf 1728715) (lf 1728715)) (node (lf 210014640652382) (lf 9076545771971115532324) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 810742502000967812) (lf 138549404860494) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56630151028807) (lf 1135006070466068532) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315693637) (lf 6789140484234552836104) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 1044926379995037734) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 1071965570347958342) (lf 2617319431)) (node (lf 3154485265) (lf 900799096083251216) (lf 3154485265) (lf 3154485265)) (node (lf 1062970472097415308) (lf 1080973869248593992) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298226494919463764140) (lf 8560117989505461846028) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731956875) (lf 878307492130979886) (lf 1153056760912593012) (lf 9731956875)) (node (lf 93696104730988573316399126) (lf 7822338316140471222316) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007206549) (lf 1130512367651176462) (lf 134705007206549) (lf 134705007206549)) (node (lf 1103514964915290292) (lf 891794095449096212) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12282159251) (lf 1080969474624847936) (lf 12282159251) (lf 12282159251)) (node (lf 4362592303) (lf 954858784286212142) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 1130533262130511942) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 9002893903664964468772) (lf 3187075) (lf 3187075))) (node (node (lf 319525) (lf 138551552344150) (lf 319525) (lf 319525)) (node (lf 48933166964805) (lf 8265042165009354391606) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274535) (lf 8707610875103090622472) (lf 7047274535) (lf 7047274535)) (node (lf 3227975) (lf 1153056755678101542) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355901063) (lf 878300893047848976) (lf 1153051260267364422) (lf 13355901063)) (node (lf 925713) (lf 8265096187314162008080) (lf 925713) (lf 925713)) (node (lf 53331750412361) (lf 1080980466318344270) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407344877742) (lf 140746884251660) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 44531361882121) (lf 864790095440904244) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558581) (lf 1135001672419557420) (lf 35737953558581) (lf 35737953558581)) (node (lf 103366625961301253300994070) (lf 1130512368188047382) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913385) (lf 7305649325995941199894) (lf 7986913385) (lf 7986913385))) (node (node (lf 118759605059720) (lf 109964249710664) (lf 118759605059720) (lf 118759605059720)) (node (lf 106115624304824) (lf 8264961099116549947444) (lf 106115624304824) (lf 106115624304824)) (node (lf 12986944728738600517712) (lf 1130538760896692312) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162383) (lf 8560262117887677497380) (lf 3162383) (lf 3162383))) (node (node (lf 466953) (lf 7527046280379342618640) (lf 466953) (lf 466953)) (node (lf 48933703852041) (lf 9298113876334496874550) (lf 48933703852041) (lf 48933703852041)) (node (lf 15503777959) (lf 9002893888271801679880) (lf 15503777959) (lf 15503777959)) (node (lf 3391829) (lf 972878680488017976) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 7969885260326791331908) (lf 1597575)) (node (lf 130303739125901) (lf 7379508356586416799760) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 105558888267840) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1153040260990173192) (lf 1941613) (lf 1941613))) (node (node (lf 909820592747806859) (lf 1080953530431176720) (lf 140753461166160) (lf 909820592747806859)) (node (lf 64324987297813) (lf 810742496161595436) (lf 64324987297813) (lf 64324987297813)) (node (lf 101553901350691461164236816) (lf 1130493675550572552) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 140753663541480) (lf 8781388847497343172622) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 945853788350218387) (lf 100066497577014) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1548467) (lf 8855256906177794457646) (lf 1548467) (lf 1548467)) (node (lf 123159866671304) (lf 1130531060959739942) (lf 123159866671304) (lf 123159866671304)) (node (lf 1711436585663037500) (lf 9076843001849941131286) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 319523) (lf 1135019269370642508) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 9298077846437966217268) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 8559919828922833928200) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 8707691956389057855526) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 9076770969544670511172) (lf 10000343173)) (node (lf 61026049810471) (lf 9297978747454954586128) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344237589254090412032012) (lf 8265060189303468556360) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 675616915288408076) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112711552835717) (lf 94563771899948) (lf 9076870068527682142312) (lf 112711552835717)) (node (lf 9002839869819446395028) (lf 864785691690139692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 1130504670935449612) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566517) (lf 9002749779680795328532) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 105558351306816) (lf 1237015) (lf 1237015)) (node (lf 499765) (lf 9298059828740921819182) (lf 499765) (lf 499765)) (node (lf 1810525) (lf 1130512371275055172) (lf 1810525) (lf 1810525)) (node (lf 1720439936224313406) (lf 828752496758816804) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 8412526040113556504708) (lf 116561319477332) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848834) (lf 7379562420672666271798) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906709733) (lf 7969732104954111623176) (lf 15906709733) (lf 15906709733)) (node (lf 3506491) (lf 8707836071577133973542) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764852231) (lf 3408255) (lf 8560262136579375169606) (lf 4764852231)) (node (lf 925743) (lf 918813494055895056) (lf 925743) (lf 925743)) (node (lf 61028331806735) (lf 112155958034508) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584210991) (lf 882782498147827724) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745239183) (lf 954858784151855150) (lf 11745239183) (lf 11745239183)) (node (lf 135802505339063) (lf 9298077842039919706156) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406036) (lf 1130537656418992142) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986896983) (lf 9002902902068126203924) (lf 7986896983) (lf 7986896983))) (node (node (lf 14563860629) (lf 1135012667535679552) (lf 14563860629) (lf 14563860629)) (node (lf 516143) (lf 1008901980485763118) (lf 516143) (lf 516143)) (node (lf 16980353229) (lf 140754334302278) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 8707755005684329529380) (lf 3293443) (lf 3293443))) (node (node (lf 466983) (lf 1135030259721961507) (lf 466983) (lf 466983)) (node (lf 57729796874311) (lf 7822338321638029361206) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798663) (lf 7231952413996934955016) (lf 7986798663) (lf 7986798663)) (node (lf 3490121) (lf 8560172056890246201400) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9740205138888510980100) (lf 864770297789153296) (lf 1153056757825585222) (lf 9740205138888510980100)) (node (lf 3691421747) (lf 1080943082923016208) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412305) (lf 138546787303502) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211053) (lf 9003074034455920082956) (lf 7584211053) (lf 7584211053))) (node (node (lf 139273) (lf 107214463942708) (lf 139273) (lf 139273)) (node (lf 4362543159) (lf 7084360467899201519662) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 1130494776941264932) (lf 1777753) (lf 1777753)) (node (lf 7986815033) (lf 9002749780780306956310) (lf 7986815033) (lf 7986815033))) (node (node (lf 761877) (lf 1080973874818842696) (lf 761877) (lf 761877)) (node (lf 140750441922744) (lf 864790089736650804) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214564942040) (lf 1130537662458789992) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277077) (lf 9076770951952484466724) (lf 3277077) (lf 3277077))) (node (node (lf 1400875) (lf 8264916043329066860560) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 8855446061760190873654) (lf 119310502125765) (lf 119310502125765)) (node (lf 925801) (lf 7969885227341442498568) (lf 925801) (lf 925801)) (node (lf 3408215) (lf 1098979471933440056) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p33495 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1641c384eb000a0f123e9c059070e069c2f5916b03a63be416282e31ee647bc27980058fa61f6442488350eda1e0c03f8005029148a601080c8a43f16fc90f52278e023dca912c23b0ccd488e17181d2a4431a448a7520d871a483290fd21b0c0d487635387270da1486e34b8f748deb0e14019839f23f612e437a8f7105663ae290cc20d0661468e8d187c88deb00cc1cf91fb09663dc42e086f48e5317a41e844d789ae1ca436852178bd20e3c20283cca42b1a9c376520d809a4832903c58d0d2a481a909c5eb22d5484617386f0a41f00ac019802f1d723d4426a838d0b86483620583aea4173dbc34a8f74a4131a5430352078c263dba902c3870bbe13a41e25203a2661f523cfc8130f3d48060b681671ed23ae4275811523e547fe299844ca3fb19442d086d0a3f70e142dd84b7073d462e1c784032315453603c914ca3f31a9c2e685aca3ef12e41cf51f1a3de47c40a451f58b9a134c8c6479b871a1e6a8f9c387078a051c8f8d1310fb147be2ef84f307890f3e2f982f180da0f3a177c2ef064a0bc28f6c5c10c1547ae36882870cb147a641e8778a3cf0e3c1e45131906a1e0a161c07307990afe161831f057d2a6603c9130866f0cdc5c4834515310cde19d8335066e2aa28f2c1a5008e06da36cc5550dab145c2be46598db2164c36a46558cb2164432a51e38ab247863a085808f47215441d87a2a3bf1afc3608c2ca3bb1d2c2c151db8ba206fa8ecc0950181475e35386d2a3ab0c748e9c56f031d47462ac874a83ab0da41b581d4a39f0d9c17451cd8fc621443f551cba396423c84087071ff1472e8e590850e0a3fda8e5c7090e063ffa71bc10501de03e471b51c9812a03928e3c7150e991bd635386d68de31bc42cd86f4a38b19343a450fda1fa14f2433c363228916160728207012a08c22c1c5850a52160a3e0c86706361f143e051c385a2470643087b7908a1eda8dfc56f0af946f604a80c2a37706a41038028a373179433651b7847228228dac36306ed46ce00e85aca167178c1e1c3870785402685987050e064022859d0170e1242ca8d8c38700ca0f128d7c6fb0df240128d6c2bb02d60b028d5c1a70be216b208dc11b096146a62f8806b03a1469e8d38a2d0d7a28928d3c6bf0d8229ea8d2c4cb2319468e425876e8f4f20f43d351a1a1be1fba8cfc7d310921db242dc85b10ba1fd28cec1e303f6376a8cdcd6923331bdc6b5519787f20f7c6535195840a09228c9c45d14a546461a5915ea31f12fc42987f9908a1fe28c6c38d081a462e02183aea31316b438b86ad0a79461e2f28606a30b1b9c421c8530e1e1d963b28842a307151438e517f870a0e721dfc387077d437e42487d28ce3092433842a7854e1a4c2e387270e92446c28c86d08d531c5c35442a78d26171c39386510c9e1d2c3a4834b0aae45fc2be821f0a6a19cc88d90df221a1b4c1538330a3030e142d983eb073945fe3a5834b0ce6446c86f910d040a1b4c15882288d531aa429e517d8d9e1cc2065c4210a8610fa063c0c70022032a872c36921c945ee2ad83a3089d45e636586c70b5945de3708736a2eb0d143178722a2e7150428685768e67157c399517188fa197484f4381834a01042e782b103790dfe1c0831d06fd1d6e02683aa8eb300343ad8758a28301dc8a0516fa1ba20528b6c5c3075145ae0d382e103a545a62f581d2a2cf1704303428b85160cc28b2c55b08a5458e8b18ff71ff21bf48005163a2c642043809090a2c71c2437f9086a2c30e340d2804f0051457e10282288efb212c3be515d8ba2013c1d6515b90261f3a8acc6a70de51e662f491548ec71d8c3cc5157813e00a2402c83510090f2e1c783caa2ab0e3c1e651538bde17dc125514d871e45328a8c321049d438e32d824e8fdb438c3f6514f8c2e19b28a6c5f70799452e0d381d4a29304c409b8028a28f16843695145840a093a8a1c55b09b945062f983d1871e0f4289fc38f0bee0f4289ec34d06f91fa642e87e8a2771f343bfc8350efd20ae41e882aa27344e464c864715f544e6321864d15f11ec62ab844e8ed71dac3d851378ab20d4489ac7150e6544ce42587c8a26317dc0e947fd90ba1ff23b3c7670fd944be4278816a25b1ff442e884c90072074401512b8eca2002894c55f08a9449e1a5910885931c4c164870aa24b0d641af8b22a2471afc1a08720a2431ebc4228852a23f0814125511d8bce1812307c58f0ddd1836306858f0c1d446e2cd85a10cd944662c785910cd943862b690e0a22f04ec1d384e490731d9c41c50f3868643ca875c2fb21d5445639d9113a1ba2132888c85f109e440a887c56d0cba1cda886c34b06ed440e19f9102a1b30c3c86c510b835206ac1985109840a08ba883c27504e6296a882c71506a6193439a51038aa61afc390510186aa43aa3c3c8510f0d43fe071818ea1fb046c0c647ad90a21eb287dc391072614f287cc5050946130a87bc4a309f143d603b83cca1e7154c3148722a1e30a0c877c205069e0cc2876c34f045d43ae13f82d0a1d3154c39050e7827205e2872c15303191e6e2e683ae8ceb21243cd46738ce6166433a481f8cba15b437187368eaf1d5c40f858ca1c720ec43147a590761e92870c65d0e79437e1b1874a822f045c014484f90a2213a86ec85d10b5436e18f82eaa1b30d241bb478d869e08aa3b4c7690f19) (ReplayFast.packedGroup 6 0x1ace38b86b283a3069c0e841cf834e073a216c391085906fe0d281be837b06940de41b9834a06e20ddc1a5037507360d381cc87570e341d543b1871a0ec230ec7190c391cc638a87308e5f1c54397472d8e2a1cb2147c1ab051d12c61c984b0836f06940db47358e2a1cd2874c34721d10eb61c683ac87530e341d451698be61e0a8aec075242544161c6915ca1eb157c88250f180be01947474f75805216740e84f73829a00a2119c7770f8d08b6116832104653dc603683d08f7f149c18d87bf101d3dbe03683ca9c8b00e47224f6d804203027b5c5ef22a93da620383cf871e0f3a7acc5c924353cae1b390f08f7f20743df4ef980d620823d0c7c30f411eee16c8330800b1eec0028f2a9d2f17b4376400583c600123ddcef9000a1eec03588211ee63a5c3dd816d1df13d463eb8f3fa3d2035277ccf3f03f2001275cc1a703aa062274bc6fd1ed120860d388208fef21443fb4e45870a16cc8fb4dbd8bea0b8c8ac4a9980f244fa1cfc385073d20ce2e3921c9063069c41848018a4e2004422880a90630b8454c482980e60f42410c5f524451eee3dd8dbc8fa71a9c3e7c5f50dd91eee0fd8004829304540a4479d80ee485a266c4cd0a791e0e1c790f48edb1634418884b10410f262ad84de85e317a4005c38f05e100160028f6b001617a41c783d30791135e425882880173d640028f6b0016135c7b483e507ae1db46de8f511e5648f40cf80650bc617942f3816102ce3dbc7b98ef91d7213a408a82cd02921e0c41a879d0476071a3bbc8490eed1ea641e883289af05b426b4781842e16dc21d923689af3dac6de87d31b7a3dac00283d307b648cc7a841478b86051a005c00b09ad002600481448edb00147b583e507ae36f491f8f5080173dac2f58f3f000a0f4c0058f6b0bd600141e99242828f1354906405790ba1eec18d400b9ee647b43d44005801600140368dbd00f248aa002c00b1eb2015c002806b1e5601a40298ef90bc64802076c5e70c16164c37740059ed6002c0028f2b03c236f2002c05700a6007403a80711d2e3be42f58dbd1eb2051c91880ed1df236f474b81471ed217ac00282c5039e08d49058778800b3be40028f7305c6073c1b58188828f483c0b58eb901da045403f814709e63dcc17186f080af015c03584d683a70a7425e812c8297176c23183c2828f1db44248781028d015e79f81f71b79002e7b580571b7a0f3402b8dbd1ed6002c0a5816102da074a270c42f2379052e722841102963cfc7b487cf248d052e79f8e450822491c79f8ef91eb23da42f5814b058a0b1c2704e4581ce023c01e80f91c89002e02b8dbd1ed6002c1e6c38f0bd210241e644e5834e2a62270cf2b075f069c8b442e789c214ac272400b9ed6015c6de82e71eb2002c208816103a7015c6de8f591df20ebc7ac8f691df213ac0318f6b00ae36f41c38f2b034e17ac0e98167058a0b8c75c8f73022a47c23bcc05f070e13ac1e291f30fae002441e8779019d002e00581611df1002e0058f2b075f178c0329200873b0e341d7400b8c1a0e1c0d385eb22d6074c30591ed1df20b1417185af0b7e3dc40318f731eda1a942ef84f323de1f543ec884b106a20843c181490016481c7ba42e79e7e0b9c2d7839d0822103c7b48f510b6e489c7b6523ba3d21f5a913c7011eea3dcc34b923a873b182c2f584d685cf3cfc1ce8ef905ce489c923523b8bce181a913c4111ed21f3e0d385eb244e074a173d247034e17ac0e9860b05ce17047b987a98df63dc21cec39d09af3cac0ef8f3e873b3d6403192451c8a3cfc1c381a70bd648fc0e981d11ea20b141ce84111ed213ac91d8eb9011a3da41b385eb06e23d4472283050e0e1c047b88f731eea170435384d70c0e1a5c7b684570876290c86c8a20873b48fc7a880370bd6069c0e88235070e183430586790b7e3db421d839d0f9e204c3d4821706e209ea924ca3124820dc452052459e7e4914923c1df1e55491679f81a70bd6074c92284111ed2491c77c922785ce489a923cf59248a10447b485eb034e074c1628f3f029713ac03183870e0e3dc47ba85c10c0e1a547b785db078a1f6441a8783029549162f581a703a2074c1b3803d1e7e023c30581070b823dc49228ef905ce1bec7b95245827e0622921c60b0b261bb2920c36105d20c7c1bb520b8bb6482a91fc5eb247b103c919523b807212e408a839f02921f1c91cc8490f01015e07f8056a4370e34024921aa46f184c31952318c0e48be30685c308290b6e16d83308f3f1e7c3ed521b88920eb2221c447088614f202bcf6b00ae48ac2d781a70bd6074c303860b058a48bc7b981f71e7e45ac77c92311ea216dc90d8f6ca463102c2008f69000a3d62917c5eb2461487e02c9204a3471c9c3a5405780ae3daa002c5df0009015e02b921f0fa717ac91547c9909620842c646f5834e074a02bd22b0fa648bc02b8f73246a3d447b485e91eda069c0e99227058a3cfc8b58ef909da1f2202bd2351ea200cc7b492371e56015c0f28f3f23461bd291bc5e92463069c91881d2a46b17a420092338b86182a3e4c055070a00cc03f876f0eda212c42487c90f0247ec1ce839f02923dc421d84b30972044c7228eb9008a0acc09e523185c648c28d1d1a300fd48c60fb8f3ea45f485c3e9522d8fb6199c40988368fa73d640fb8f3f0fa648ae0f08f2a800b)) (q (ReplayFast.packedGroup 6 0x3dbc93b896914a625b4043915690bb12f461e47559ede21741ea8e4102f63ad2048c00d1d66001441d80911c6a3a4c7468e990eaa3a5403184eb12ce3a6c002883b24f1259e01b85d5244e480c1e2475580da1e649388e9a812302441788005001a20ec75987551eb63bec22e8c4509e606247bf83690de11d56002885101220bc4006883b1d661d549369265106a3d84937921f0b0520d69398c468eab001471e8ef71dea15d422e8437188e30ec2ab844f01a314cc2be40919ede0014006883b1d662144880805b012200fc3aa845d24da03423aacf4f1eba390c9329213006e489c3e587f3106a127a048c0051d66003441d8f6f10a2440402d92751eb63d4c7bb8e471d760e1c22e8037244e024408a89670ea949d642e926d88ba13ac622523189d613b47b251019c7a3bec77e8ef71dea15d422e8437006e489c24c82338fe61f2a068cf531eee391c06880370466489a41dc83b00da1e648808f5307d63dda006d26d1c6a48c4759926d001a001474c92751d3649e674c8eb31d1a0bc474a84eb000a21440868a56a4eb3a3402192711d2a018c27585d5078a1f64402857522fb145438184b322f949c61e786fd1d4549b6006800524da0bc4938816924f149c693682f1001a00149388583243e3d8493a526d801a010c1c68eb3000a3dbc936816910a2217422e8a5312d2455e040818b0a62455a90bd2171e8149b67b7800d000a49b40b39279a4ea49de22e885ca4eb0014428810d14a549ce2b7818aa4e30014428800d24df043493340d19c8e0244068526d800a21447b7800d021a0014529845d24d73d747ad92698e123cf2933ca59232649962ba8f5aa4b33d047bb81e71e593d8622f845d1ec1483626c879a9ecf48347a586fd1e850036002800d1ece38d41788e9507ba3a64918c16924b13d9e021800d0b860e741d6855b1d660014918808100da2144306818903160dac29984530c8e1a5c7b3845d13f2094c50752638bca48f28abc18903160c941938533023e455a930cf3d07ba3d0292fcefb07ba3bda006ceb3000a48c4036806b001a492a918c043021a023a724ce9b246205b48fa8e910e0a3a8201acd050a790036413816d249a05a487f838707be017c77e8e491e5e3af41638115012200d40cf81452262003292acf87053a288a87fc8271eba49348fa87051ec5161e8bf858707853ace92f806924aa1e64759803f007a43fc002525f80d249543cc8eb3008600140b1883aa4bb3ca40ef8f3ca4b73a541ea8e92a4b305ec74547558eaa1f1a90dd21b1e79495e7ae81e31e51495692b80051d66010c01e9255007e43fe04390fea4ab01a492a525780d20f2a92ac3cb243b48747ae83eb1e9d44061fa83e91ea93ace034800522020f2c759808f02c6039c0b08f411d223cf42ba83dd08ba311c2c1921f1e8e052c927c60d0fae19e49274eb380d20f2c8808005011e058c073816102b6209c7a08e911e863cf4759857500be175422e83c30faa1f5c89987f30f8a127424c8f3b0d0e10bc9078f44a4a7491485952518baa0f0a927c7f3093949367a183df1e79492e74d83df1d29491e2ea868d078649168d0849ca4633a641fa8e9aa45716fc3025227886e460290ec3df07aa3d52909c42f086e10e47a78f5f241f17241d6520d8e024832905c68d0d163e0a880c2f500d200141e581632416440490e85832446484c90f920ea44747e4306521d87964874911845d1d3215d462a81df09d23a3c9088ea2a4470bd474a8f5b06e2117c2ba8c0b1ec20dfc90fc6950c194876623857503be3cb42f581530de944060029101188a2114908921b03f23ddc2748f88a43707e47ae521783f23dda909c3071809483e4258e9508be3d82906c7091f11482e0028827107648fc8bbd17707ba481e0ef8f2ca2ef077c7945101a2ee4402900d11b1d2d47e63a3837ea35f17948a7517d873a1734750517788ba445e74c87091d3544067ad87091eb943fe4288a5310ba1174722ce8b02f638d242ece4302f63ada428c0f101f638d2425c45d08b63a7a413c8271eb60f7c7bb48498a62137a422c1f903be3cba41ec5f103a120ee41d8f5b07aa3d4a41dc3e907ba3d3a41ac68d1eb9209e1fa83dd1eb90a9e30b82a68f0319fc3c04825871a47e2411c6f7235d207638a917c903715ac8bb40cb88e2032a409c55b222d06c60ce81b087330e141cc439b870a0e6a1d0c3850741204617b9100838f067c0e343c5870e0f12407c36b21fd0f061c383c0878f0e1c1e347c587de39123c7c7c50f1d1dce40e87728fcf207440d47df903a1f9a3e1c81d0fbd1d863e187608ee31f0c3b8475f90261d7a3edc8130fb51f9641d87e48f5f21143d7475d90a21d7218dc85106351f8e42887e28f7b21743de409390ba024a3d9c85d0f651e5e41a87968fe720f43f94795907a1e523bac84b0ee91d5642487548b1b209c2c6480d904a1632405c8230b19149e40885269013202c2934807901a149a3dec8070a4d1dce40785268ebb2024293431b8f7a0c6a049c773012500363ae800c8eab1d54006475f8ebe00323b0c761001947f639385c723f947de2f1806508ba0f0a8f9c5ef23cd052e02f814aa3e30f9490f42c3871e0b0a0eac1a703a9476e0d291daa353069c8d4411b8726046a859c06521651cce38a87328eb70e343ad51ef86c644328b6c38d22d9) (ReplayFast.packedGroup 6 0x480c37e8ef91ec920ee02d80d48f2b1e547ae84111eb51e5620384091eed126602e839980d644fa02ec005020a0174747800d07323a642088498893b0d941be4399800a00341e9805d1d1e127474a87950bc643c42ba9253109620ec74d840f1d2645f474e84350b6e127c3f887ef2266437c1cc8505078920ee37e87031d411e56346868b0d0a3a6c74e917d1d3d1276204849983c63a6a1cdd119230d0176006808d000a03c402e839b082210247968f2908ba29b427584e91de23cdc0b08f250e0e209c79a439b80ba0014078800d011a0f4c797839b08ba017c2ea83c30fae1fcc4b491a123490e6e02e800d1e5247ec203840323263c9c0b08e4080bb0014078800d011a0f4c02e849902da05840b3849d0812103c119845d107508ce00280f124ca3d6c75b8f4f097200e44288f6122fa3d7c21a839b04661e528bec5e524411e5624f839b04ea1f2c3ca819a893b12640b0800d000a469424c816d093a078c7bb449d89320584720917d03c63d5224cc00501e200341e9809108221024207925d08ba47dc90b87d70fe612642ba81df1e8112660028499093a10d433c81df0d0a3d148d78f46a42f077c79d52138dfe1c14750cea11d45481e2598039073d464e79791931e59480e9348f5ca30310d48c051a5811a11748d251fb9e52101c7964ebba3f6101c75d51fb9eb6100c7a951a182c6058492c4e41800a003427f8395082601b4720808d2349390622f8e4107a21bf42f991a0a34b03c442851a18bde3e3a4b4c00512d2142453651938e123c928bec00d000a100c7ae86fd0e0603c47b28f630d4e3d840468850893342cc8d08498a2ef12e41cd51578b7e181a88bc4eb14d944063f9849ea1ff117c1e885ef1ef53d461b1837a9e0317bc1e84eff8d5a3a5a77ac55509b93aee2068f4e9d431a9c7504eb38aae1132720c45f07a217bc7c24e3da342126a099c133023d38d601b92268d4f1a9c74b4dbd8b760e7a4b4c5ff0939211602187c58b860eb216fc5330b010a762f3860a801b3acc16f816d0f8a003404088051d22077c747400d85be1f14759829d001a00f44b4816d1d223a340028e8f058e041492447c585be05b47b7829d001a00f475987c5108a039c6de8e3500be001422e8e3d10763c9271ec18906d20d945e882fd180936f671a925c908b05b400289691c7a3bdc79e8f2901e20b1c4228a308f8b1f14035880583120da41b581cc8f8b05b4048451586ca062216fcf6f05be3a547598e8d1d3213ac28a829d000a15d462a8583188a487c42545d7807247ea16fc5151d6638d4759829d1ede39040738515000a175c16f845d00be1f144028f2d107747dc11c8f50900b49b400247c588ba3bec7788575249e47da16fc83b0bce182c2c986f305be06222ebc5d7240e3d022ebc00524ba49b477981df1de114567b7829d001a00f475980050bae1f147468e9b1d323a542ea84eb00c60f143ec88050aea45f428a8e93096e1bf43848ea11d4636f474847c58bae3dbc14e8eb3000a1f1477c883b08ba3114724926d09e63dfa724cefb09d23c0241dcef71eb64994918927318a91f1600287c524d649b490b47c59de607e477e45d79ede0a74006803d1d66001441d81671c923a347458e9b1d1e3a6474a85d700ca13ac2ba83c50faa1f6489988050f8a45f47494e499ede0a74759800524ae392493687549c933bc40f18efc9c830014078927324cd20ee41d91171d2120ee7b7829d1d6620ec0024e3d81e2464a422c369031120ee90d9259108a49b477947559eee078c796429d801a3acc00287551ede487471a883b02da05a47b78e4124b6487401e829d010238f47244eb58bce490a724c18b24e614c42948e4589c6147a71ed1ed0b3a167c2f285e71ec20bbc0c592730a6238f2720cf3d07aa3cea71ec189064a0c741b2811f057200a405a8e3d09062e9417c8bea9c7b0c1c608429da4b620ec078921d02da05a471e82bf10a211dc22e8f4f1d6e3cf47b1829d097a289428c8a289c7b38f422e925c9c7b29b40c48325063a0d9441382b912ce1b847a547559d6600143aa8e8d1c7a492c74a83dd1d3205a40b691f5247e3a2c7488ea1057e3a3c14e82c724c6212c7204e3d80da1e64724496980d6023a413c5e724291d56006838d007a00147b7875502d2059c41392610b860e741d68139026225a404080b522ee069c0144969800a3acc92f80f1031249cc1b483650de225a271ac06b0bd63ae23aacf6f001a00f475980050eaa05b48fa8e350b860e748d285191c7939065b882ef0bce48f271ec5c31c7a00f41d6839d0ab63d641c68e41010202d4305859f0052047c19281889c8303c415f8189063a0da41b287350de21d344b48f4c9c7b3bcc77f86fb0c16179c7804e358eaa05b48fa82bf1ede001492680f11c6a020487f83df08ba495475e4e358eaa3acc0028f6f02da49340c4836b06d20734422496992ce11dc22e8a3b05963d924b3ca2306062912424c289023d1d567b7800d071a00f47598005104e03c42e1839d075a1d549318f608eab156c413817310921d540408851831249cc1b28a6f032e29123aac55b104e00f404780b50eaa00a2424c59f23da21240c54755895a047c26f831f064a0a24146828506221834369874306f902464228f4303c63c92006c09102d239140028eb3001a02440b4875510a2))) (q (q (ReplayFast.packedGroup 6 0x3ab408385d689a3103c204d0bb00b63e348578703219a1c241c0901080b71dec02d840f0811016e85780e900b642643bd8107035a08b474082130fa61e5c26847d380ce100c7b587992132432434290bb0d360fd4569405b80b613462688f2080b73ab43bd80e901ce42bc02d90990aea212c40290bb104a20d41ee87d2906b15d409f8834904b11743e9480581d2039c3bd8ead00b642648578575109604fc1fa880520ea01b441a845f1049212e1e98403081e41d485d880588ba491a3cbd0af20ea13ac1ee8ace8ef7134479090af2092075c7e6806b03de42ec2f586f5058a074411a81eb202200ec2de81ad01d242641f4877b1d5a041c740822d08a2084c21b808d15951dee85783e901d2039c00487c7073e059c773400980b61ddc91c8009019d1386298857c81d3138407446e587ba42622ebc17b1d010e7e25c839e89c301a46c484d11f1a01040b0901103f2077c74644d183de075c0f590bb1f9a4574808440983de42ea074c0e91d0200f4204907500da13443cb90ba89a3102483a806d0baa1dea204c409215e3c8475686e5213110260748e81007a3c848578067011e0f4c2708fcd00c2102483a84eb0bc60f143ea913303be40440b38ee703ae13447c690bb0702103c86685d72091102620481e32175138603380e91d0200f40478095215e069c12290c909c241d41c78403081217dc2728029209242ec84c869b03a20d9c144868305da059c773811f020a12e42568a7889c3019c12290c901d23a0401e808f07a63c848578d8900c613ac2ed83c50faa44cc26890bb081e39248248f8d0b7a00ec270917e81d342bc0748ead100a019c050808f008601048248f8d045a084c42580f913e9212e1f49098900b03a47568067014203e440290750806102482490bb21321144346843714ce1a6c0f182451f9920168578f2101f213ac40284d121752016050840f20924264228843714c513460fc81ef09a103a6074884b1d1603340428167100a062480883711f9a0dac1b291b69d1b42ec7248fcc9d1705ec7734e498bd61714720c6f503a206f479581ba9c7b17440de484b81d20334857817b1dce059c8088371109525a61a5837710a30c9c117484b831249cc1b28a411496141c524483d8ba206ea41dc041036d20967b590c88fa70bc483a47978812023a1e6c06d07991dee89f8fcc8dcb03c422e91168d5f010c207808e8bab42bc0ee81e709a33e34808838108af1c0c866445188a214b422b44cd807245da24cc6470d350916123883c81ab12bc357811e80bb1344266400d801a0414002400d801a023406a84991d2a1b9402e8e99082205b474d8e9124260014425885080bb03543728e8d001a023424c8e9500ba01ac1e9800509fe15d42758a6d14fa212c2c185f103a21bd412282c50baa3a6c34a8a7f04d609d44fe8a4906961de618683768bab13ac03185d503f20f1474887d902ce44c40a48e8a8dcb035402e816302c2484474c8e910e023a8a353c4eb1de5184611a91a886f30d841bc4587806e10dc1e0c49b0fe21fbc89990df0b0d08ce2fa81d0841b08342d64145823e00a206ac05d01aa3be4119805f000a117400683d3028a10448ae86110fae0f0c1e086e51c9213ac7bf461180d617ac0e8823501e23cfa0a2c0d502da001407880d50466017c22e805d001a0f4c0a28f770baa0f0c3eb91e90c2208d411e91a91ef5184641d81611df5051600280f100ba035477c823300be117400683d30aea491c7c484e9011a29b206ac05d00d60354908880481ab00341e9805d04660354208840f0bd60014078805f08ba05148be86111ea63dfc7bc85df086a1a2c71e83c28c2345f42ba86111e963cec7a29205086a1a2c88087d68c231c1c3808f911f2a17049044145801a017411980d5082201ac2f586f503a20d9c00280f100be1174127832106ee05147a08f7f06e20a9e3708c1e828b0f4c2ba81451e963d1c9028685248905161b8808d1489035600280f10466017c22e805d00d6003430887791e860a9c7c485f52422074437a8efd046a0b1406a877b2262051408a81691d790a9e006840d1eaa0014078823300be11741e985df0df60f0c7c38f8b0fae1fcc35382a724163e0c21a849a8d4f0014119845d00be00341e985df07861f5c8f480f10d4e3e123bcc00d00ba01ac1198611081a0014078805f08ba0f4c2ea83c30fae1fcc3cb868d03f2126c7a58f3b1e9a10d437b8f451e920a9c3bc479788ba017c2ea83c30fae47a407885f503a208d406a477988ba017c2ea83c30fae47a407881f91e8e1a9e11e80d48c230014078845d07a618447b385750bea48440e882350d4e3d0c1b887968d4f175438487791de5184602f800508ba0ecc0d383d308263d047bb86ff0e0a17543468f7f1efa0f0c2fa88250d4e1f5c3088f7b0f5208f433347979dfa20ec0cd87970ef5136626c83b08f2b1664327423380ba00341198ebb0f2a0e542fd8969082605b479e86ff0e0a3d943e98f6292d3001434680f300ba01ac00683d3080e17dc87f89691e8220c477c8efb09ca07447bf82dd046a1bdc41d8f7d1f021ddc3f7849b085e10d47bc82a70b8e1c9c127820d040a195a4b4c6ff0e0a3dfc90a8f7c846701744b4800d09323d7420784ff07a6023411987070e023d8c4138f6484673cf48ae8167046525a602e85fb0932) (ReplayFast.packedGroup 6 0x3782973c61908594a8e2a78efd254510c62928431098109462388c04849b0944193824ca2eb150c9099174a5cb190c22652e389461ef2970c65d21a94b7e36d82eaa49b1cec878830324994b76370929aa5b71ffc4279100a5b31b8425184210a92433439d52d78d7e1b0462952d58f661eaa95dc5592575404e3329012a5a7151489152d188fa294a967c03f011d4b361a69134a5970d343a2837ca5930d24187837aa58f01c40e652c58bfe430294cd29910a54b0e3a4837ea5830cf40d7830505494afe2e581baa57b0d8c86c485986863d9c361878f10b24a8a95dc74522694ae62a787228f831b8c13f87c10e754ade37092b5908643a2959c70f21e21cea871c0cd21c54ac603a81cca55f172c0dc52ada226445214ac2950305448689082a0a55709fc17d82a0a5531d0c1bf52a78a82143c2bb52a5861e0dfa951c62f0a9e1c92950d0dd21c14a7e2a79174a53b0c5415044418842110294dc4a30a0a13e294cc7f909854a5e0e491cea52b190431b85aca527021c088529186b2496e2b5925aa51f1b84946c3590e751de61b08778a517200c27c52898aee1f9c42352878ace3f32942c6e30e1d216e25185050dc2130c42d873aa4bb0d4c92e52838aae15f293fc0b924fd4a0632f873ca4ff02cc014527d817a193491f527b8a66114a93cc7f9083e12fc93bc395089d49d622787fb8b920e723b5c76b0ff549c63619252a4df1f7c21e526da3821cea935c0bd022149a6210843ca4cf04e426f526583820b3a929c34124a549762ac925c8f931f243ea52638dc61cec878870ca2d706b48b55261895a047a92fc78f0ff549763a09216a4b71b8439d5259909a448a92bc22924ab172c0de525385461ebc4298720a49f0d2c857524d8d821c3a925c1390d6a0af2924c1c3059d491e13f86e303860b3c3db88611f99490e2108468a47f034422952398a9e189c918c3470e4548a609c82bca44f17fc3864ebd8b263af2910c6bd0d7e2e3a90dc237059d485e3229134a427215c3f38576a41b1b8c87f8fcca3073f3435e885f109e460a905c647241302f411752038a96448a8fdc56f21c942ee375827f217547de1a690ae9ec70dac7b151e98be6479a8dbc7ed08c946be2b6842123254696332873ca343217c8cfc84f2245464e39e87ed08d145de160832b045545ae050822ca27f02840c151178dc61af42b6835d0e76444c87451158a961af439051018d7a43a287fc70f21e31d9443050d189461cfc866c77310c943263fc84bea1771f0439f50af86c60df2832c50b20c942662b683b50dd6140c25184f4a0eb1bac39d5049a1ba3f32808c56d1f9b0d74371873a9f1b14c426d4f8184fe015a7b3c33d0a9202bc7b2c12b03053d8e06f91d29e7718bc79d4f618ada0d74371911522453d3606f824e9e8f17ac0e74f3f8eca214a401c80310c93cee77e91748fbf1f7c42b4f298b9e06e2793c8530eca1c4a790c42d0a793bf642a87e508813bee11482090c9d3bce26f84db1de301349074ee78b8e1b4c75ec5a10c9d3aee02581b69d6f17140dc4ead80ee0f2a751c361061a0dea74dc5c51c5701040dd411780de045a6dec09502212b4e29f91be959f01cc7b54835897a36f2403c767100d091603882448bab011c0dd414b8ba22b3a02dc04b106900be2ea90bb15a6016c715802f1d36052a750c00f03793a7e914813c9d3b1aac1474e9b8b8a461a74cc04502793a560dd8e9383a23cac37a4e9180ea45aa747c04b0b9e0adc0de4e8d8ffe13d2745c04907553a062e8804f076136261b090d895a700bc2ea90bb0d2a4342567c04f07392b2e026920c90971f9440348358b8a0abe15781bc904b01dc3cc48058b7a45fa30ec4290c39175e14182ec899b17a416140558b86102c305402fa192016c715802f0baa42ec2eb80551d02011c0a540f58b8a182a02ac5d5217600ac007805b1c5607840fb81ed01ea3f348088f8d22ba013c0258f2120923b9c02a807f0ede44cc84c805b1c5600b42669074880b17a4202860a899b1e6484c8405086e133485745d78bae3e342e283d300b638ac0f08fcd0bd6182a2ebc05b03da38aa2eac05b03f638aa22bc5f703a100b62ed8059005a116c07b8457078500be02d8e2b005e052e0f68f8c80a70a440d8402f80b638ac0299011005e07847e6405380b607dc715402fa192426402d8e2b1b12040c0fd90bb0b8a39240de805300f201c415790751d5a3b9c1f0802f0296115e8cf807e80b7016c22b816d2021115e22b8d8903d6077c7c687d31f991396020808e88af07e485d44098b9e06f2041c28306ce0bb202dcd89215e016c7c68041010601b420490bb0baa3f3427284570bee074479585d688af102485d805b1f1a010485784570379175620485d521751dee2c791548dcb17bc34d44d1869e4422204c3cd010503a605e84508107102483a90af0dca362402d8f8d0fa63f3402085c5037a03a40418ead020e1dec740805b09a23e32041d0991b12016c7c687d31f9a1714041907501d2039c857845d0aea494c33c86850c12179486447d3808201ac72447978b8a06ea041c0832131175e0dd84578b9e115a268c2af1d15020e83a84d101d2020c02d8f8d008236242098e490b8a3f340de85d70ef7077c80845d789a2412407483d300b63e348578381055e433477385bb00720e7c3e390df23ee)) (q (ReplayFast.packedGroup 6 0x19da9cfd39f16ca513e32e8b50a73f197c9cf544d807a030aa25c28905d951261b2944786960df211fc6e3047d5116321872ca8871204232544182561b04151543f8bd216b2a10c6b5284150f618f82eca877128c260543985fe2dda7b6c0451eda3a62a1bc365265d12ae25684ab051d50d61908376a867054c920543186ba1bac8e190748ec3048c0938760a28f171c8a353aba5e6054c9d5932aa85f08a4a16c5cb284550ae1029109285308aca13c047201150960a79260a84701040de5421835a0a82a0fd1032226496aa0ec5c10c0e166c369541b8bd64d42938c553025649c2a0cc58f0da538f60278e3ca82f170436952538aa6494aa0ac22f0456504e0238408a8234f6c3a853b98dc64ee2a07c363265d50361ac90e0a8171b8c87f54098de2406aa03c025002e0302a02c3510d9e157439a54038ab6115429b84e2a8031e8c02082b8a7ff0d248da53fd8c5e31c29fdc52109f14fe62e285c1057d4fde03583aea7eb0e8c8a153f3984202a460b53f18352069c12547a385724f740dd421b8f46086a9f7c6eb0e7d486638c9218a39f090c8e7415982b2055c01453eda7ce01d41245049909a15b4824534d8e2e4d329f5c045008e0afa9f4c26904ee2be29f3c24f04924f962f886f4a7c7003c07246b78d6e1d5a9f0c80309e926464c88995005117569ee85d505714f7e4269114a7bb0ae42e782bca67b0a0c99e5357a6ae4f7459653db8abe4f6a9eec26104ae2b129edc6430e6908fe1ad90dd0f6608fc02b53d9809247629ebc55b08994f561b290d8a7574eac17653d39b9636d40f98dd4a7a314e429784dca79f15b46105343a68606329e6c27304ee30d29e5c475235d464e2b69192a793019c0358248a52f055494b53c786560aac11553c584e6097459653c38b3a168c33653c1869e06cc9cc437b86ca0dea9dfc1f703f607847ce53bd83be37329ddce2703de37229dcc6e117f14a861ae92a0a76f0f646fe53b585060ba298fd31f04514ece0c6806f031d4ec6371870ca75f21349d6d0dd20e946168c290e8a71f328c0fc8cac9bbb4e3c6ee53ab8bea01c40e853a990be41d29d3c5e70ddd4e9603391c8a74712c429e53a186be496a9cfc66519014e7639f866518414e6e3db82d2a73300f4114539780d608ca9cac24f049217c49c9c06b0de94e462b59280a1df0dac87741b58c8206d29c7cdc903ba389a9c6c33b0e411ce63718ab6847f08fc39c538b82720afa9c4c64704591cce3218732a70f191c11551a58ada46929c2c06700de05c29c1c16503194e0609c828526f94d7e0d5935ea4f714a493d4f7382a23dca9bfc067011d4df60a69260a6f70f9c7fc431982f205cc034808e847f0c6411f82cea6f3213c3915377850a43ba9b3c0e326cd1f7e0d98135057d02a694f87df01514dd60d991bca6e7063c04a9348a6e31b4415e536f8ab64d029b6c3a308a102a62a7862f01514dae2159348a6d30cac190820ca6cf03840145365825e00a29b1c8c1118a16b24eec9d913ba16b29b0c62915b54d7e1428028a6bb156c1d1933b09b54d6e1d181390a36450a9acc24b26a2093a106d10b041a0cc29abc26104da2a529aac0470f2d4d3e1ab934ea6a701c4410535180e21bd29a7c35516394d361438330a6970e341c784128c1f164c3075349831a063c03780e4a68f01241d846ad8d5a16b27b8c41d1ee2104a9a2c06b03994d0e09f82d0a6830e8c226533f8746146c17340a98152110623a84408c3b082430e533d86d20cc299dc53708994ae631392b8a67304e41735337907a06ec020841c836b0d3c0da9263840a08aa334c6690cd616b22c3c35d24c5148e1ea85868863148c21851838ace460a93ec55924f94a061af9280a1ef158c87b530984c24c2231ec4710c7900b61f0802c873f00e41cf507586ba41d2402c03b100920d601c8834a01317140de500786ca474a33fc4630cfe176c11e86130ccd0ab680486f70dfe1bf480341bf8b9606fa08cc2ad023113662e684d8907b013c41e52bb869a4aea422c40f1089476e02791daa66b15bc28c857ea66744147ac8228a6630d4409c86cf057941d62b59074a65f1d0c89e532d8ade1d1c2c050f78a0243da293c4210a92149a995c15306d20ba2994c33b22294c9e323822e9d3f193439942d589de1d720dfc047044a06fa169c2d5062a0b4a0eac1d503193a760228e9e8233046474e53258b96088c0dd44d9809a1362991c65d162d4c8605e864ea63f191c06151b3803e46ca8fec69723f94c76023931c8eeb16fc3ba531d8b9608940dd531b8dda0bb298cc4bd16994c5e0b682bca62b14748f352318aa648c222bc07908ad4c4e341897ea623362437a530f83de0012986c08d0c15001e21b80068eeb1a5c30340b18822182a003c3d5006e126c2c387f1000e1dd4058530b8bd6181a983d307261227cc12c8a4ca61309541318a00a60f27b49838a16a28f451c328530784de2822982c5a10cad185e30b91aaa6070e341c7841885c70b8c3775301905a456c8bf52ff8bd607427bac1a71ee920762ae835110394bf62b385470eb94bee105824ea5f30e341c8844c8c7b150c22046358c7a18d42d652f78d921b342d652f58b36163c36b4729883a1ca420a52f386d2054c0c452f186d205640c452ef86ca1d42976c19510f94bae8168e0f07b6414a974c3d507da) (q (ReplayFast.packedGroup 6 0xcb40d285f7231216b46c085ef1ac60fa46b7816302da33e41768d330596546aa1fc1a50b8a50faaaad14d05e517de38c8717071e17daaa9c665165555462f8871908ba19dc1238c9caa9f1c5c3e7554d8e2e5522aa5c68d195155262f986ecaa8f352c3818d42aa8b1bdc01755439ab61bdc6ae4c8f8e2e1c541588c8eaa830fb46b1553f9aaa0f846b1553d99d605ec663553b8e2e1bb2a9cc6e11b2d54de1f68d50a87f1c6438b838f287d54d638c853b0a6a14bc6a68d3f071e4622a99c7051ad154b62e887170e2a54b2a8bc7150dee545c69c84d3293954c632e8b3ca9d753ac0a5552f887645faa96c4d30da154ae3708b1aaa531b84491552786460ca438a83770e954e9e38b93a6aa4b54946a183eb1ac154961f783f51a81548e6a686ff1a555486a878d30aa3f547c1ef83eb1a7d547e6a883d91a8154366b586ff1a5d34c6a868d30aa3b0f7c6b0551b9a3e0cbc194824b1afa08ec699832306520ddc1b88b10aa3315f48e355178dfe1bf469855158b1e1bb2a89c5ed0ced544638c8717034a0e342e885acaa1f1c2437e8d3aaa1b1bfc6bb5501869a5402723c2151c8d542ea858a870c5e299aa85c62b0c5229a2000c3d5086a16dc1e1800122fd504e2b7940386ca0632980c2b1282546c62f191b08f0310ec01b93010f013b260028fff1bcf0a7c7644dc3a8062ee20f8c1f11b86379c0ec8dd683e3542c0f881e51e61542e7a281db1f3d54262ad84daaa0f01ac0e85505817a08b2a81c34d0e5d54063a28730a9ff154c2bb912f21d14b0e18792c2a4530a0c1859228a9fb210c9c654fb86961de2399c34d0e861ccaa7cc5e923cd192632486cb0e69514e2b887511d3d4a6628487109d43480c361929889f71b8427d41cf839e07342c78ea0a8670c34a19537d8ace514a99ac13126f946961af91a48d67155499a428d851a1aca018c0310009216e2b5885aa1770d7485d47c186ba1f021e0c3d5078149361ac924ca9ef0d7458854f583de075c7db54f39bde0fac70d42b985762b2c15c54f1868a1c82a77c31d05d9143628689770a0225c2a56c1b329594de619d93788a1b141c28689bea77b4ef47cb81e11bbd4ef60fb93bca9db17341d854eb89a60af2a74c12102dd539e00c800f018117de2fb85aca68f11249a354e583ea076c7db54e39bbe0f646f054e19fbe0f6c7f654df86a21cd2a6ec62f1cdd536e0eb81ed1ba1534e0d294d2a6eb0d3c1159375045d5366770817b1cd904ce2568132a9af0fcc81554d58c8a50129c7d38f03ee07ec69954d3835208aaa68c5cb0cad533e0a58450a99b4b1c11985d6a99708541098e6ea99312bc9b8475ba20a0ea43ad85cd057d49b62e1839c85af0d7493682d6a78f41d45e253bf869e4f1a6cdc1051b354e8e9df93a303c607e46e553a3a77e37540ef8de4a60b157c2264dd3850a374a796c5932609374e1968287274536fe7968dd303ae36fa796c1ed03c23cb2a63c3ad002a16b2a62d4c510e2095443654c584da098445654c38a263022a60c0bb005104ce1428132a97f165c2d286569c57172c71554bd907a137415b84daa977065c0ca8a40a9730d3c15e5365808a4d92a5bc0c9022152d6828908107ce38328bbc34f22ed52ce2e483a8a68f17249a354b1864a0c7416054af850a0b02a56c13500a1139603684e4a7a701049bf4dc1832a28ba0fecdc103fa52b40ee81f527a507f66e081fd03ce4f4aa56cdb703d23c926e0cdc1295a07640f893d2a95b3e740ed8de49b833d0c79781e51b813dde7bb94ad03ba07d46e954ad9b7e07a47964f779eee386c0ed8fbca9570cac19082c0a95314242878c26896345542cd84b0a94f0a14097811ea94b171414e54a380de01c49da54a184ae2caaa4bd49b292d527e036810ea92f525c54682691411526e139949aa93b166c2c786d0a7bb144c2878c06a4930d6c9245371a7ba4dc2a4dc25b04ce27b2a4cc56309e94a8e31783452545525e12e825313e5006e00d800f027952562d385950dad4fee9fd9122a927097c1358a94a92320f4957948fa3ca1142766c17b1d99523694091132571494e35f9252a91709fc9fe5489835e3d22647c5cf0da52eb65d68c8f17752eb635f8baca90f0f6c4bd54858e0a424a6cdc0ff01f2366aa41c19312a14f8e0c98954802300449f1548182c20632356d0fb0d5a14f29f7c193170947061ae86eb27de47049244f65867e15347b2547f839a4d1403a816ea8fb437440d54698aba136a92cd46924b151ee0c98c36a7d34fa49e65479832630d2a3bc5ff21e14fa6a2493e8a1e343c43885475a75e43caa39c30d06fd491e17c835f248d51c60ee8e0ea8df0d749f75403835e2be275dcf29255e47948ed8ebb28052eb635e8bac85470cd4151546d827e2042a35c33b0e4551a61a0823ea31317cc8c4536b8a664daa2c8c58f0b214ff6100833d06351c961a08724a6c34d846398afb0c5632629b0d3fd0c4e4d829fed3fd15f13a7e1a98e9ea8cf0d4c198546582c60632a31c5cb0c9d518637385050e1d517e1d38050991f1b046474f8186b63e02355c6ab0da551761a9864d282a43d2a1cd45d28722e12a2ec30305f62f22a2dc27f05411ace25786b2a8b30dac2cf85a50cda4fc2a2bc59f0b4a19b2a2ac0210026030aa29c56b0ada31eaa28c749249d4fbe2b593ee847f09fc11f45918b22) (ReplayFast.packedGroup 6 0x125c33c87711b0a4c742e586571992083c21b80fd000e117466e87d119621f6c6be81f903c634dc69183811df2557a3edc6971b211f4638b81fb03ee07846be8d371a4645742f5935319f64a546c784f3131d1dc61df8623032216dc21a87db19620164019917f0fa21dc4081807e8fb7188c21a861f092e0efc6a1869b0cf2064438c832f0e2e0c8c0d285c51d36335422e8cdd045e19fe02085b3820e46f224bc3bf0c46350c38c8717034a16246c28435092e35f42e2868b133216b42f38d8f0dc231b224bc623077e350c2c48d85086a0ecc0c885fb0d0e310420b8535065207e4a408d36877f350c31183b3077e116c24b819119ea16246bd86811892105c20981f902da34d22c4c7190e2a518a24bcd430c460ecc1df845b03221c6438b852f0e2a14e40d286790b124c742e58657041e1a7c3ed8497252a25b44c38417086e07e465f82af0702138c6768ccb097a268a24bc62308b64c746a187190e2a172c32b820f0fb6167424b843703f207ec0f18cbf193632f41c085f519961bdc66644978c46116c98e8d430e321c542e58657041e1f6c2d983b3032230ec20b867f008245fc0de9133092d1f6e66380fd000d19fe2e5931d007200dc65d951f055e07e465f449788b6064419487150fe2125c2b890d90e9916266a186230d360efe22d85db03221c6438b81a50b8a1f6c2d691b3130e10d421b88370cf219fc69581d1046a16241df86e12a9e00ba2c4c435002e06f40c887170e2a1f543eb91330f52199c2c48d471b0e3a3c368920719d9351e38a89bb032220d435e8ced0272268a695c32f06523484125823b11b920de34289b48fb7171422d87190e2a17ac3ed864f19ea0cbc194824b106d33d621a867d18c120de690868504762d4a3edc5eb0b8a064438c832f0e2e0ca40d286790c06335421a84370cfe3484125823b166919fe98e95168c47350c38c87151a5635142e286231a8e193c34b8d4e8c4734ac6a28d410e32188c33c867d23723522311cd411a9a352422d8d4d1a92176c33f8d2b1a8a064431188370fb642cc1e18d1700c617ac9a8815319e9353633f861f1a5635142e28719065e1c5c19181a50bca16b400b81bb045e34ac6a285c5034a1c5c38c85e50b5a005c0de81bb048a345c6a1832f03c2329408393748c4734ac6a285c51a86064438c8717034a335431185d30bca17ac6a48d170c264892311c7190e2e1c542d691b3137626d43118d4f0d2a35242ed8667046a08ec97f8d1699ab318461d89870c0616b233fcd2b1a8a35040c88cd508ba353433f87d69a9b017c38b83c30ba6177c3768d4c8cff1c643d4867f1a92179433686951a9d34ae0fc81fb03c634ac6528d1700d62084a915537811e54be0b68412aa4b017c22e9250aa47352c6a6551f8e321c5c38a81a5263a172c66385ad0c06193a413cd7b104e00baa8dc7190e2a546c327551d806e54baa8dc6971ad9545e34b8cce99db10d421b8ced263a32ea69cc7031a7153360fd8cae9a731c2469c53d189d2349a230c4610f7919d633a8d4485c71c5c2fa82e28ceb20d43e3867521be54ec2e985f50bda347c6be806521661bc41628665038d13962e784e4855f012c15753278dee13946ba51979b061bdc6ca46b78d6e1f1a272c7170e2a3a3c272516383c234a22eac6650cbe3122272d3d10da106461e981910baa4414272916307c20f6c6a0516399520f5465244e583220f4c2ea910509ca329ca9b8d3e8bab17541e9832f064614d41948d43107a54442f585e50c1a33e4905824b26e5350e29d852f089e4c742264cf98a7614bc67c883d089d33e61978323264d17562ea819109ca54fc6564ce782f633aa2eac4e50322465c65483e71aa106462ea806700d20ca429a81908bab010427285d5071a16542ce81bd07a60c8c1968d432a3e546c8f68d551a8a0f546b145d586460cb42ea91632a7a38f22eac3d30082023c67c802109ca0c8c19681a51a8605a40b68ce724fe17540db4ce780820f4c272853b065e023c67c8d4302da05a40b18329013e03647b494cd2a2e339c1ea8d1903be34b2673ccc102f6339aa8bcd2f03be346a67cc041065a14e40d2802919f2458e1e98041011e139419783231a8620f4882920b0c1a458ca8b8d5107c6358aa8bc3f507ba35528b1cd532a3a35ba6a1cd4322c6354c1ea8d60a2c70fa41eb8d509a8734fc6a083dd1a853da61978323036e06f42e5822e99f3058c0b4811e89cb0f4c67c95172ab613948b1952502da3da4a91516387a633e4a8b955b09ca50fc1c787190a760c8c29a852f065a14e40d285d11c7a462c2fb9189027254f426f838122c60fd4ab1c1e31a3954f68fa951a89cb1394a1f8d45107a174471e918b220a04e405e953caa2f33e4a1f95171a8a5586a1f81a50ba217dcaa4c1e11a3d545e67c83f92a925444ab086ff0dee545c6478d68aac314d41c781a50a5e1c6429d85d1231235aaaa4c7171a9655246a64d4b8dfe1bdc6958c8f1a95557e6c786f71b195576309867b0c65556e0d28cf9194a174429a838f0a5e1c6429d9189196a50fc6568ca907a6052c1fa8cab2ab3134caabc6f7196533e667c83f307a60fac7b78ca8aa83078c650551b82d24c5a3d0d54d196916360cf86a5059a16343d081c699f350fc1e99541195a01b43bd943f2a8232b41c787190a761c5c29a83290a5e))))) (q (q (q (ReplayFast.packedGroup 6 0xffc205807b0c3e54442e9883d03220cbc191822f0d361a2c0fd81e11a3e17d49c793011aaa35fc6be8d81070e01642da845b0c261a941e189af0f91001e000853b0c3e441441e852f08a602dc05e95110322001c06985eb0d36016a069c32f0a6a0ca4125934880b7040c3458a5a800f000429d861f220a20f42978453017a54440c885e50bda040452b86e103f63602000c0011532001c000943f000707ecaa440018002000c6aa81fb000d000e00380011a7e00cc0018d43032206942e280d31aae16dc21a917f0f9620ac02d820f01e635642038679230d03ce33e923680b7000469f800301a6355c21a8007006606442db917f0f8e17141c287190e2e069475b8797002e16b42f580f31a32356c0f282b11a59001e0018d430002064438c832f0e2e0c8c0d280070b8a50fc69f8ca71d36016c0698d57045e10d42038d5919aa19fc1cc44078e321c5c2f285ad13321a546af40d3800250fc6a185890d2e357a02dc001000e50fc0018d430cf21a2c2c48d56800f00040038ca700023554069805a8733117c66b40d38002355406981f91a59034e00080d280b7078c68c4007834a016c1cc8007195e172c1e0c5f72a81001e1df838f1a861c5c0d284e507821c0c37e8d871b26162400385f325290f061c787190a7614d429781a51ae235d42e586f7231235da1dfc535065251921ccc05b071e000c6a181910e320cbc38b8329034a35ec6a28cad263a172c66385f70b5a10dc68f85ef01fa35f4125823b16660234506405b871e000c6a187190e2e14bc29c81a500b60efc1cc8d451afa10d42f785ad0b9e35fc1e08d6f09b612dc6b785350a5e15f42ba8c66878314d41948406873314d419483991a920f04203c407159e063a1e0c1a50e2e1c641c785ef0b5a173caa343998732000c21a838f1a86064438c8717034a0f042f785ad0b9e078c69284570e06347222bcd250a5e14e4203816919ca138c42e43c183c6348a1dfc05b071e1c6438b81a5195a32c42f785ad0b9e32cc075c6f70f41016e001805b194a10d4656867d0cb6187c6a1832f065203ac34d8b4908ae092c9c780731042323caab8cb480b7000c33e865b0c3e350c0c88041077e16c434d83c1086a1e04620840708ae16cc02d8cc50b9e1c0c66544578cb60cbc194824f08ae2d2411e8496878319f432d832f06520f042d9824f08ae078c68b43c18c3e0cbc191822f198210e410b8adc80b700040d2805b008206ec1078535071e069429787190a7646242d88003086a5574416915b1c6a460466680390dfa4c9c0b48cba877f000c33e861f1a8a10d46a2865b1a86064429785390d3631042038d6f077e173c6bf84db096e31a21dfc1911a86310432d8329034a17dc99b8d1f223e08ec5a440f38ba617942f385eb1ab2357468c86130d4a067c3ab40eb846a08ec22b8ca081a73be41c0954280b7352ca9a400380023544a1f8d63000600046a8943f1ac60e3c38c853b0a6a14bc0d285cf2312323ca8640078e321c54a6840039ad21bdcaa68d6a800300040018d63000e35a40fd81f903c632a46978d1b1df24662003c1fb03f232a41c08d2e800700046a185c52a36171400086231a86064438c832f0e2e0ca42978539034a35940018d670bb6184c00385ad0bce17ac6b58d1b01a6330c125823b03c2077c6548d2f0cfe0e0402d8cd91ad233a427184632631034e0cf85b7070e54743e390df0eae1b7c8d84007802e1e5c0008d650006359c30985db0c4616dc6a1838703220cbc191852f0e2a14e411780071a5e016c9808ce909c635a425e8835139621a435b4007803e0cbc19481f703be32a468d867f049e4bfa001c00100061a546b640038e3246e2000c6231a86064438c8717034a001c00185c50bca16b400b879701a619b400b832f064619e434a822f01d610d40008ce3048a458c2d98cb681d71a546c540d38e321c54348864e8007188c0018435086e034c6bd931d198d034e0038623000610d421b80d301d64c743498cce81d7188c0018435299a07e40f18d351a423be41c0802f0dee361a069cd430b1235ec24f80d28007001c6a183b30322000c2c480eb1af6034c122868b1a3e31040ef8413082e05b469940eb9a86000c2c4800707660644197832301a6127c050822f01d6010488c81ba81d7533420b86871881034e38c832f065219b433985f10491000e00381910cf203ac001931d198e0efc24f8cb8800703ac33c80070c460ecc0c885231af6331c0008cdb048a347c0f081df195a34cc083952f27a500062db805f08ba03cc24d83c10fe21fbc00184d72266437c3bb800101a6162c12986328a47001c07586790322127c1df849703f607e464e8cd31df20e0467086f719bd127e1d98245093e011c0f181fb03f2328468a8067020e54da24fc1e319790efe22e95250fae1fcc078849a81d70efc311867901d60284003819101fa1a8429181fb1c6a07e40f187cb0fe6126c24f8571238e19d412285f12aa2334c9c9804106123da233ac0a10652328402090d91ed1148e38b8d7b19b616dca8e82450f8e347c86f91b10dc23a5c6c043bf800e1a4c6a185cb000e0efc69481e11a52078c656819103c6077c6998381055e35fc8cb8ceb0cea3602075c05f08ba03ac291449799b6078c66843bf8e2e091430b898708ba338a003c6231a861c6438a81a5077e) (ReplayFast.packedGroup 6 0x20d68d291132651209e3848883032624ca410c821133218bc46448218c4e18a445c468d8e12168c2ca838f0b4e0e3420985830e8a1d1c4c1897f237e15542ab89710da2259432786bd0c4e425c34690b88fe709fc93847f183de075c7de47ef8e2a1d2a3edc6fd12991f5e1b191948f9353ec8a547bb9cc205ec76947098f920f4c38487030f751f461b88fd88f931c241f483ef07ae0f4c2ce8595071e182c82947bb871e0e343dd902107ea40723ddc3e307ba40b23abc56f0a79086610c87568f4324e41cb89468f3f077c7da470987a616742ca838f0e121e7c305905e8f3f0e3c384838d203e0fac828470987a616742ca860b071a1c223b8c2131cf11d5e21d88b88e131c2481583d921011c261ef83d520711c0e2ce85950c151bf61da89408dcb272c36089128dbf0ed44d646b78b4616742ca85a713ba265431389e48d0f0e341c994688cff12f414f8902878f1e7c1e34675876a554a319c0a71171188e1b5818e8bef155c97c45d38b3a165430245d187e64eda0d1c1a103460c6a2d9d0dd234916c62a9926f246116661b5818c8b1746944d645898ada26b2291c08d082913962ce85a70dd9135e2bd857921f5135623f8986893f1af44c5449b8aca158c4d444978a12263c245808d112d117e28489be88af115c4c384891369115e238847d1331101e8d980e487ff12f41d042dd85ba1eea1e1c58f0b32194a1e0c6cf24510e661a286290a8a1c8a157d1fb0de10796244847d1875040e88280bd107903ae241848f08ee3182069c5550af901ee1bf8377069a1d22016c1eb1ff1001e2ff860118b1000e2ac95008003001c0018d610002544471e807b1a5e0ac46b487030df200b203dc7010e1200b66b585e71ac5001e0038003005a358a003c007000238f4191832d0816051ca75402d800e000c69795332a5a0002003c0030002544471e82b1000e17d48cd80012a22001c2f580031ac5001e00180012a2220f419783230a6a0ca40038d630bca102c12591050c1a33e490581e4800f001c00180011ad638f415886f71ad1001e00095110bce000c68d81e31ac5000e0008e3d06460cb40168003000e47d426a9316800f01ec0009511000e034c2fa819081a701ec003950f00f634c4003c003005a00042e8852f0a720e04003400380021744016918b231a544400185f5107a01ec2fd8e810e320e3438b91ab09321a3406980eb1912040c6b981f91a6e0e041578d8d097633ba081c0010ba200b48c5918d2a22000c2fa807b01a6116c6a986fd1ab903ae0fc80eb08b634b46a98d5d09da058467b40eb9ab2363c2748d7281a701ec00085d1005a46347409511000617d438c838d0e2e46ac346883d0bf6126463e8c771c7a034c0e58bed0dd614146bb40d3a68a2d4c12d8d891845000e000883d00f617ec740800309321a342e8802d231646340f181911a3234746918381055e116c692839919c9000e00085d1005a463403d95630002174403d800301d6040c74782af1a71000e00085d1005a462ca8885ed1d0201ec001883d0e2e1c5436880d281d700042e8807b0e2e1c5425d86d101d506460f181f91a29040e0f18ce481d7078c69240d38e06361c323868d1912078c9e88d1880f700b400180010ba201ec2078d7b263a331c06982af19cd034e016800100f6103c2068d6f2a22034c699407b805a000c00095111c7a20f4882814b00f604e4191832d057a47d4075860d0c8e209c69a87011ae103ae6998d6f01a7077c68f85f50e02360203dc0010296441401685d10a720e04157816d079100b6000802d00f6034cab080012a2235542f583c281a707ec03dc0011c7a01ec158802d194e32cca1f80eb195901ee01680010ba206940698ca7287e01ea069c02d0002034cab081f71a59034e2fd938e805b00042e881030e320e3438b80d3235654442f58191000635ec6be931d005a331a0c8c1fb02070ecc38c8001071a1c5c2e880d3235654442fa85eb000620f46578cad196232d498e868d08b6326c07e81030c8e441474095590835040e0888a7081a70004a88810301a6552c3428cad0bca32c2069c1030d1a1a140698001080e5442081c1910002544408183c107fe101e2f2954887ff000c0f08d211a464c740168cbc87830cbc1948ca1195a17941258cb108b608ec59a860316a5040e0fd954080f70f046564003800601ec0818cad2a8201ec0018103195a000441e861f065e0c8c11795110bea32d49c793012aad040e000883d0c3e0cbc191822f02060ca429a818e8207000471e804f071a0cb429c81a502050e6625d8c768207019c04a91611ee64d9408f407b800220f430f832f064608bc00195110ba6064429a8329287e17942f5868b049601ec1cc884480f7329c6588ca10c26116c11d922d2165016e29a852f2a31000e30f800300b60004a88807b287e1b9203dc001107a0cbc191822f2a22064403d85e50bd6180c88280bd07fe040c52943ff81a6116c1e1c1e11a3101ee000883d065e0c8c117807b2a2214d4194841b0d3644143358399817a079605b934880b7000c03d861f000254440fd95610d16079420d805a83cb17942f385eb01a6078468c8d1d08b64f4463e40d383c2348a02dc0010ba214ec2978539220a052c229938f26020abc1e44007855e137a001c0012a22016c2f880070816000a02dc001000e)) (q (ReplayFast.packedGroup 6 0x1a1c0b4816b0a3637a47f294871fe52316181833500660a940f7870c90d7153436090f880b31c541488033004e005c87290fb00b215744e19495027a1b044cc8eec8e5f0d4c322872e904f0d4c90b476f8abe209a2c5c9c30272319a2c4d25b139d13e6384852312f5109e63494e11bc90e0e35e89c286f3162427c838f071a0e0c0b3816b06f10e0e2c5842707062434019859d0b2a007c00b81bd03a21bcc36b8ec303ae3afa36bc5950b4e1b4c36b855d0e861914966458b884e162a379c38d07261ad435f86c113ca26544e1458b918a094c47344f989f2279495485898b4e16542ce85a313ba109c12f88e689f30e0c4868553084e239c891884d21ba162a213c4270706243401984f913ca1afc88188530f5e493c96088c489f3109c8fb44b38c8a498a213c4270b2a005c1c181bd121a0cfc01984b313ca154c35f910310a6215c3d787692582060c46280a1232112ce48683050b2a005c0de85a30b3a169c3a189dd0c0e17fc18691ef1e8606bc46244278b2a005c1c181bd121a00cc2d1859d003e169c49386f504fe0be437786e324a627943a189dd0c0e17fc7e481d71f110e0e1a48779003e167495e81d111ce0c3c2d3892703861bbc18086e31f450de6384841512f50496184837880ff070c7dc4033987600cc0b684b30b12255408780df04b6239a02cc59d0b4e1bba019c4b312aa0c1c09085890b3a16541c7838d006605bc046897b0c1618047f68fdf07aa3fe2019cc3b0b1205fc07384ff10d616741c783830b4e0e3409f816302a6249c37989cf0dce3fcc6f48fe507b60164019807f12f61dbc28d89c3135a049425185690eb213e4213880099370b347f94c8f86a20af2634d4e307ce0fcc7ec4c67871a0e4c36789958aba138a36fd3e31139162644e93e3096712cc61d86df13ca165400b85a70b121de46c4834b121a1b4c0de88c50d7e0c14a4445898b3a007c2d389270dde1bd437183010b123e8c95e81c311cd1b7e4f2859d0b2a007c00b85a702da0c3c186890d0da6249c37a81bd0d7e161c37786e30c0b07b471845879e6a07846e244b3896630ec2ce8595003e005c2d3834d0e86503c75188e7124e452c952837f037a1bbc0b681c30dc63cdc0f68dda896712cc44e93e90b0e1d222c4c9e50b2a169c48686d30d7e0bec80b4587869a1de40908c3b0b4e16542ce85a313ba16244938587138604ac9ea890c8b0f0e341c9851b280a1574271897b139e243435a85fd0ad60bec2c34589896622749f4834d02420e341c9872b0e4e138c4e1812b121a0c3c15e832500f512ce25989950b4e16542ce85a313ba30ec27f81210dbe270c095890d061e4af4473866f0cbe18140468589139e05bc94084a30dc204fc94546058b4e16542ce85a313ba0e344bd8605072e17f482146df8b4e16542ce85a313ba30ec28d897b0c0a273c37684850bfa1b8484844b3896627942d385950b3a168c4ee8c3b071e319c486812b1386146c4bd8605139e17f437686e10dbe41ba633c6b7118a169c2ca859d0b46277495e825911cd1ade1c8838d0c9a02f489444b382421c6c25986b7138604ac486830f06921c6c2d38c668d6f16542d3838d0726156c27192c30da512ce38d85a70b2a16742d189dd1876265432786b70966270c28d860512f617f4242908a89671c6c2d38121096604ac486830f0692319e86c832526e130ee384897b1876148c44e81210b2a169c1c693e3061e31a44864c3b824230ec6334c698256270c17381d50da5319e384897b27c605e4046889c98771c244bd81210b3a007c00b85a7004a2b740b989cf02a6249c37986f50dce0c047d1817b0386396447391ef01812b76046817883ab0e341c9855d09b901760ea871507220e341c9855d00ba136a0eac027002e270c09e835115ba009c00b813d138630ec0af816b0e2a249c2ce83910b4e0e4c4e786f30dce075463389950abe14f20eac59d003e0e347f28f15058e07547d54c67939e249c37385a70b3a1bcc63383250319319e1a8871507220e4c8d68c6718d239d421d802f0e5614f2634c715086a00bc39590fa98cf10bc00b80250192319c1128435005d319e4938301200130ee38a89270b3a169c1c689cf0de61414373903f21f6157c3958995005e10d48434add95ba249c2ce85a7139e1bcc28286e7216d2b76493859d0b4e05ac4e786f30dce406c17f837b12a9240e35e8902920f11c48ba467f8cfe43ea481c6bf120519fe196832300022b748d689070002344c1c68d4f072633c4271867e920f0004689816b1a7a0a6c2ce85a70dda54e44834add871a353c1c984db1af212dc6bc868d08be270a52bc3910726365429e49cb914611fc4da49af909e480a4ccc6e1139d263e21d84bd0305262e8b785768f1f11c44a045278f1e149a413c391071a4b92346c827071e0e3420a808d1316160c3a391bf0aaa1a343a085fb23f625c44c78193112d263e1ac83070dc2496c43087650e2214140c9889292e325044b08947129a24642b686bd0a0a0c049064523871e0e342914827a37e1c242aa89710ab2260c35e83470a7e262c2c187470e42209c426896d1ec643748d288d88eaf156438a839107261d5a4c5c68d122716542ce860690bb4374a06468d90ba1a348ee88698ab246fa42ec68d0e12160c3a0934b1266260c41391bf1ec615544b688d912e2) (ReplayFast.packedGroup 6 0x3364661810703da32a2327c9bb130e18bc45d45f78b461c542ca86570a5e22744108d64893f02c42d18595071e1a3424f87470e8a15ec2bc864f0ca217dc41090fb1aae36146b2845b106d193e32780b10d1a127c2bc857b0e8e167401290fb0652549ca0993491d22447a33fc51d0d19193e1a5868d093e15e42bd87450e8e168c2ca89ad017a193c26b832f124d127ea24867f0ab215542ca85a70da202c41c785570b46005c1c680250cae032434e8821119a41dc74190cb2096433c22d8437093e26ea33fc7570cfd272e1ef83f91bd5270e18691f891bb02c41c790a521aa116c83f467f8d1a16542d385190da215bc33f47db8cbe197446e47a1a9b6001237bd113253d19fe33f8a568443413485183d520f902c6110803327860e441c680b10aae17dc22786471386501a26ac16d0ded109e3698426816313549e1822100661d1c2d1859d002e009405887db0f4203223edd3c3044200cc3a3837f0d1a05b408840b189aa02c44438025002e030c9e1822100661d1c346837f02da366a058d3c3044200cc26a87470b4616743d080b089f307b40eb81ef1ba902c611080330fb6155427c84d50b46165400b80250192195c05893c3044200cc3a3868d0b2a169c1bf816d0da2366c455886f112602bc31786bd1cfd02c69e1822100661d1c346859d0b2a044405886a08fb74f0c1108033265a13523d0d24f0ced13e69e18221006613543a385a30b3a0d3427c44d589aa0884019868d0b3a0e3c2d3838d0a3214744a686ed0f4224cc37087db204d135626a89c3844200cc2d1859d1ec619da4d6d0fb06460cbc4ccc0010451265679281e11b6d25861b8900289ab088401981930eae1a3427f88ab0a3247ec44b889310f215ac13dc6bd05fe4832110c9611102088426a8961133226549e1827b002e0094061899f249e1a4c893499f804a005c06188ab110e168c2ca886f0cae02bca6e4999a786503c13d49958b3a169c376827b044213544b08017004a030c71b8247286624e407c8e7492c316742d1867701be25824c8c16d005925862ce85a30cee08844b0810c8f431e84499498f861a47ba4bdc017004a03224b0c01f002e00941b592f327ce081406444d58442168c2ce84d50cee206c06f86869037206c4c3848312d9206e238847712c9201627f852289ab088426a888708e2223226ac221091613523e5c32521b11e9e81b905d07b63862308cff91fb60f647f442d585aa1192092c349024913e6857867687073e2c0f18f3884f7168c2ce867684434f0c1c184f9003e005c97c82210d2a09ec1e9881b0dbd09ee9e182210d2a0e0c27c838d08a2065c0ca8383085e165400b827b000a06ec0de80bd27aa220213dc38d04f607bc816427ba78619e440287cb0f4e07bc845821503da075c13d8e0f0c223eda110c383071e417427c838d206e4be411083d307b6386400f80171037206c047422187064f0c0ca819709f2426c1c6903708a210bc33c8595002e258400281bb037a02f41108881061e0dea4b0c21503da20140eb8e190f963eec3d391a9046a09ea27cd3c30b2a005c27c49198376001227cc6470d261a4484981bb261d0e0e9e18391071a1dbc1c1844d27ae13e440dc5290b46167433b862381be188a37fc3630ae7037c0c744f989f2196c0ca88932202213486e881b112d0e0e9e186930c3e1dbc32d86ff246215cc0ca884d21ba0e0c440873d06fe0d74186887887074f0c34981970b46167433b80df06d60624087896107064bcc48c496182c20dfa481c32105c2092237fc5a30b3a007c0cb819512c222ac1b2837f061a0df433b832101be4f9a37bc6ff0dee431c37d900e8def1bdc382901a8dff406486b86ff21891b9648186e4919b168c2ca86510aae426c410c82113d62334315899e92ab05ac2714881832a065c44049398dc654a2493c00104552436000832f064608aa473c5a30b2a0e441c69407089e11442af8650918b0cec95c489d87220e3422684568a1b3ddc981850c8f1f272c23e849511191bf64a686fd12651b7e1c7838d0dbe4bac1ec86f387ce37b236fc38f071a40742e890528d0f0234087402d83de00b22c5c577233e205a2c4cf9303ae3f5227cc9bb08fe22aa213c38d0726156c2714383928211dc23f89331102148c3b784ff0a3625844a6894706021af48c243798f1e24e2019c03306f2255202ec47308423bf202cc0011c8100ce01989e506b20174874884d21ba1622019c059121a162c1ac805d0066273c2a6885a80bb0164486836d006616742d386b5070627941a884270dda1d444e787310dc214a477790e500b9109e1c189e500b2243400b8027004a007c1b693e3113a1dbc4c8855109f20ce41a887150d6a00cc2d1859d0b2a169c1c68359139e1bb492d86e110be1e1c0c180a1015e4d8c32294d529be08bc01789c30a3e14a41938e93131e02349c193bc87070db4343837100660e3c1c6838312f61c2436f86f302d6109a379c0330dbe0e3c1c686011db636ac1ed8ed28dbf1c241c7838d02da05a47628ecb07b23b1a1c1c38f071a0e0c20c808d04e622721c1c51b07051a1e36f859d0b2a1af44e184f90a36182a02cc05913ca1afc02c89e521d2214c3d787651332231202cc0330b3a0e3c2d3838d060601642b089cf0dda1b84946885f10c21eb43fb876510d6270c46286b50de6))) (q (q (ReplayFast.packedGroup 6 0x32c200bc393093e00cc2b3801f018a00941a584970ef2117c00b849f006602c42ce859506ca5124272837712721d2430386b708ae126c40a857709fe086438481d502ce4c0c2ea909c8937005c00f80c521ba126a062c017016216742ca88ed0fb6139430380c50b4717fc85f449ba502168a24bc5ab002e125c4518025093e00cc0588547003e143424d889710e64a042e9c8650fce14242bb45ab802e127c3c780328b4746944da45738ace4a02062c6db018a24e224bc497003f0094058859d003e0d8c102898f26b1007e012859d003e1f22286c363223d125e1b28017004a02c488f825d04ee23b21c6d0d304763f4a00bc025093e00cc2ce8595003e005c2d38497071a0e4c28686ef22960d9486c89390dae06f42b9819511561afc43b450da9f600921c9c025069602c42ce801f06c6447c3bc86f4871b00941a580b10b3a1de41c68363040a4d621c6c49f006616742d3802506961de437784970b2a007c00b838d0726452c1b2837721b224e40de86d70a1a14a42b986e512aa136a2b9cfd303ae3e42286c59d0b2a0e340c694812706057429182e70c16143224bc0250e861cbc95286d688bf127c2a380328827262c943440786ca01ea1c8cddd03b607d47e54091812207ac0f781d71f390866287845e818b0c340a982ee806b1424a7f4027a246142490940258b3a16541c78027003e005c2d3838d004a031401a8391011a105428d84070e661b4437681bb082608647ba943312721b943028f9088270d243e591ac880f00d41c6838f07220234489841687230314473849f006602c41c680c5280e114430f8391089e14a401a917b0e661674012836521ca4d240c6840726b2366c190816106ed101e4558893230621e210cc3650162167406f824f0a2a09341908886806b00d410c897f093e00cc058859d0b4e25b423e865d0dda25dc370909c843300d420385d304321b7a203c0350e1216742ca80170376182410c8572805b00b40024219893e00cc23b848f136900d605880350e061a6a01ac41304321c2424f8033018a1ccc01a8477092e101c4dd449787220e3422785290222058ca0144078c3e127c019923110ae1da410c803508ee0284203443b86c2109ea1e8778880f127c019854504321c2406287330b2a169c45d8345030604841b290d9084e147a01ac4130c3e086438484ff093e00cc0628733006a101c21d844b020e43ec2b084970a8a484c918449789fe02c42ce801f1376151c2bb881521ba4694479824d02c63ae221dc41304321c2427f849f006603143998391071a113c294853f0ace15dc40a881721ba213c91889bb234a1bfc47944138432127c01980c50e66005c1c8838d004a030422784510a52156c30f8413115622344498567246211dc897917288271c2424f8033003e009424884071c6e03941b19464880f0e3c1c686df0d2e1e9a10cc0c50e66260c058859d0b2a0e3c2d3836521b225b44bb88fb0dda1b4c37086bf20f6428422d90d2818b127c01980c5103603142ce85950c16168c2ca84070432194a203c407018a02c41c7838d20aa4254817908b07b20864989440788260314058861f0876125c20386df0e12165400b81bb0ae7264400244978e861a6221dc41304322082209c0c50e05101e45b89650c5625fa062c595002e031448c8413080e0314058843b092e423410a88c90cba22ea24bc43b080e085434488c88877104c2d18595080e194c06281ef2115104e48984078826086400b80250192101c291441388261d0c00b80c50b2a06ec0028017004a032473b82130c6621ba209c017004a032406283d3082608642088e9b000a125c2d185950cae07ac21d44978b3a16542d3838d061a0c3c0b386ef0da60b9c3728939214110ee058838d1ff6394c7fe8fdb0b721e02209c0c5133e005c01280c91b35101e2088110818b127c01980c5106e22342458986818b127c0198457018a0864208897b0221086605885a30b2a1a7c34d87430cad031624f8033018a0d3422b8743093903162d185950cae0e341c7841508263a6c1e9849f006602c406288050432193c23888b9080e116c10a8f5a880f08547bd4219816216741c7801f215a41847bc845b117606bc0eb88ff26223efa062c4570cf216ac2d185950b4e20dc66a848b111900d624f80330b4616541c7838d0e2a086438484070cae15cc20a85f7006a125c6b84035893e00cc20385f70e2a0314327843b006a085445c45f78b461c542ca86571aca03143278463087622e22b9c5a30e2a165432b881b116e260c4b2862f1ac9101e24f80330bee086438483230a6a0ca4297871507220e34226861f113a22dc4c1896d068a1514391884d21ba469446c85730162127c01985f704321c2419483230a5e0e341c8844d113a1c544b689830a8a187c45b83450e46213486e91a511b20cbc127840708fe220a44ed34b0d2e0df22fbc52f0e2a168c2ca865125f217da25bc0011a0e340c25b8d0e880f0e3400080050e2a168c2ca852f0722113432883230b3a169c0128407215e1a5c0f78d62910f3a441bb4219864614d4194938306ed031600b8025018a000438a838d0c9e20dc0028d410432330a41bc47108fe221a01ac0010a6a14bc058838f07220e4c686845b0069118e0008215000910ee00080b1071e0e3423880051ace35046a884630876) (ReplayFast.packedGroup 6 0x7b40eb8dd88f4f0d2c00a81a9034a008c98f94d28f1f15bc00e802324e606341b580e48f03155c91f476f827e50c23b6c26d04f2231a3abc36b11dd1c2645786bf11951c0e348824a8dff244436089c685d30c7417446fd8d7a240237cc47324851b9636f92d114b51b7e248848f08ee29c236ec6e314751b5ea8589f71402189c50146b7849e4fc42d940198032003c061469986ca4b2a319c019001e18ca346c28306160af233fc3b520c919c62b786088cd30dac8e946578ad211ec235c3b508d5194e04681108c9f0dac06f81888c6b1b0442d46338ade175406d818a88af140422b445988b2116c3ae885f0e6d1186102824922121184114462d8ade203a111c3510e61087610e82230661011604580850051005e04a8045002d186641e8e2b08a1185e03983ca8c13155c2c04605829e055424d411780924d1c1d885cd0e69026630c80990859005e00b81168bef005ca6345dd802e4d7a2ebc01726c9056600b81588bab005c7b945b3802e4d9a106c017041916b600b93688b57005c94a45a7802e19a22cec0172291165600b86348a73005c97b4523802e49fa25cc0172375113600b9178877f005c2d64029802e00a20c8c3df248a549202ac04b1c91007e0c880550bf6007c9c74191877e06420a2c01702c6010c0a2432d89460ca62a58ea085e3010c1d5423384660bb40e6419f8b6621320c8c19100aa007c38b87cf2a41064600f819100a9018e9bf800c80b714648d34055803e0154000805b194607ac64f405b800207b40fb8d0080ab015400f84b900b6058c291405b80aa007c194832306ee016c194871500aa007c19183770e9a018c2e180430a320e72031c0550652007c19183770fde0bc40cf85e70bd6018a0cfc055003e0ca419183770fde0bc438b832d26364e9c9c98063865e1a5434b8001064608ac33c8063089a067a291c32906460ddc02d44e58b7e12ee34b86508973007c0008d0903d634ca00fc01f0a6a0ca4a40439f83de0e7a00fc01f097212de25b81ef0973000468481fb193d118e2318d64896f07b4656439f83ae347a0a4c00103c607bc67f401f8a6a0ca400f915d0319007e02a8719065e0ca40a4801f0bd22b3c34a8670803f17a425d91ed246a0bc41978329049612e400f839f096e35841f68caa896f0fc41f48ca8873f0e7c29c852f09b6000467f84b704762cda25dd54d0f3a17a4000832f064648d43ba91ed0c1608ac2d7844d1a1a33fc6858d1119e6340c687823b0bba184c03083850b191136297853b089a0cb419482f303ae346c6938d211a2e085421a86e3155d12e668b81e1194905260a4816d0971067e000832f064608ac194824b070e1c54686800519fe342c68885db08b6067c11d8613151e2d5433386dd0c5a1db225cc001073e33fc0f08c9e873f075c0f68ca0803f000400f8d0c829301542ca814900c50b8e17186650cba2d82171cb4f0cbe31f20eac5d52a622cd20a4c001065e0c8c194860d0d2a1a5c125822b0292346c68e8d271a460f7422d84e9188905260a4800103ae094c68380051a2213a41ee8b38829300040eb8d071a1a3444274823b1525018e68c800103ae341202ac0011a2612ec6af85a71b06139467880551a9e16f40318d7907ae0e7c3e390df029234a403292050b2a365a0a4c59d0976357c2d38d8300c635e42728cf10002344c02a8d4f0b7a0f5c1cf87c721be052465b84b90a7214bc26e915d1df233f40ea8c4c8293000468981db23e234a41718d9680c70004689806303da32da031c16d0b3901562d38d830002344c03180550bd616aa031c0170976357c2d38d830b3a170c14e8d970bbe139467880011a261c6438b8d7909d2148c03189730fb216b489885eb1a52076c0328cb702c233f416681488a4735e425d8d5f0002344c29185ab83ae34a22cac7170b29018e8d883c51a52018c8ae8cfc8b4f00040f78d128977000468984bb1b0607742d344bb89ca33c4aa68d970002344c19183290a5e0cb429c85e923da3654160829f0976353c27184bd0df235e43ce86e32aaa2dca25dc01719e200046898d95053e0cb419182c10e321c5c29785390b8601542d68d7909be12ec48045a7a29a34a22cecd3d000207ac68945958bce1bb2291c017034e1c6438b83e307ae360c6a785eb0b8616b2272c0011a2613940f58d3c89cb000468981ed02ce32da26bd2d724422e5224fd21d0009126e00b80b52981125e6f08de507be378a230c0170b96185a1c7cc550a0a313a075c0eb03ca31021bcc42f090611c40f28c4884f70c2c041421986d2054c18585d681630ed482d40338dc2493200bc21900661a3427f8519002e02c44df89a90ada47ec3ab892304f6275a058c219006616742d386ed002e0d6434685190dc2496c42f884f0162268c3ab9101137502c634680b1071e237426b8d6b1b1e116c6ae4219832e005e23082190a46005c230894d128219fc019859d0b4e13fc28d86ed128e1b841c9837908fa23744ad876f0e99118600b846100662534370859d0b4e1bb410c80b1071e3d8c46b89410dfa199483c4461802e24cc2ce838f0b4e253437686e112821bf423b905a88bf037c97944578dc20e4e2b584a30a8215dc40a90dd0ffa1cdc23084f48433005c44080330d1a47ec3ab851912e107562798d96818b0dac7a64025891e262c940401f83da)) (q (ReplayFast.packedGroup 6 0xd94a24833129a61dd40a4439f830a19420c8c45d03210e36a2b824a844f15bc0c64185a3f60c1c1ac818524b6247c80889a4830b217c42781850b12089c15dc5550a5d089e0c985970b521b443b68f6306da43a437e81a5035248c430f878d08c615bc2d2859f0b2e005401186770d36089c18e818d057646fc2ab80c9261a044215dc15f27060afa113d0e90dfa06940d582bb235a1c0a0c2c56f10be213c0c985a90b3e1bb41b685a50b2e069c0d581a50e1206140c6831d06d60e7c2aa85570da21db433b82bb0eae1bfc113838c8dff274c3ab89b7138e199428290b0857700540d581a5004648c487486fd0c3e0b0415d94d302ce52da1cfc56f031a0c741cf852f8a3246fa1cfc5970b5206ac0d286d1237e13fc87f8227a35a1bfa0c2c5a90b3e1bb40d381a5073e06a40c281ab0b52167c376852f0662217c42785a502c205948df85550eda3d8c33b91dd10be213c2aa876d0aae21843b280150046044406482270d360d3c2fd86ff0e191db64539101111d14be2978d3b02ca46fa384c85f109e47548e9870929a6187c918825b0ead1c269398669002a008ca62810f021a058c06487038aae46fa36ac54b0d7a1414a7e469581a615547c64651832e2422314c84f25a517de0d381a906d620da272c5670e7912ee25d876d10da09bc44f44bb90fa255c13888b288c7118c45688d304de23a2231c4631166098c463446384aa09644ab439f9f46075c7a5423d847a08ec75241f186ca07c2191c4cb08850c2619e82010f8107c62cb85a903e21c5429783230a760c24369839f09760df400f85f70c521bfc32884e52682266c2318471136d13960f8871506460df42d284e5029119460f883090b2e16a438a86d3073e0c8c1be84bb0e9218a435f85f70a8a0d1437f801f0a7614bc0d286510d2a1b5468546958d7e1c5437f801f0a7614bc34a86d58c5e4d0447e4695834e075c6904651834e06a430f86930e46092c42688cf21ba4e8448246298e2a16940d28d0f042a361c27281ef1afd17de2cb85a90e2a1b4c0d289090fb606bc68744bb83e20c8c1be839f0612165c0f887150b4a1d1c00f86510bee12ec4f3868b08c517de2cb85a90e2a1b4c29a852f1b0e1b5437f44bb8b2e16a438a86d3034a18a43f782151a1d0e7e0d283090b2e16a40f887150da61c2468781a703ae3492184c1f106460ddc1cf830909751626371892a897707c42d4859f0dde165c30381a7034a12ec69481d71a2512ee38a85a50b2e069c0d481a50d2a12ec12585891a1a33fc688823b0dc623422c4c1a703ae349c69086e3042a22c21cfc1f10293069c0d28149073e34220f8c7c903e1111e2b7858083e31c0c410910b0692059c1ba858903e2187c2d2859f0b2e16a40b686d310b61bfc173923d088e17dc04687d90b061a84437c19527d1216e2cb85a90da6187c2cf8015034a008c3d080c1011a182c350886f0c52216c487486f9222216e0d7886e888f442c1a4882106ea1c0c2c481f10b3e48f42cb85a90da605b400a81a50b06216c2ad8447073a1e8404687db032a1f6242dc61f10b6114c299948090b700540d280230182041c10a800c8b1320841878821035206ac19883750b2e069c2d481a50da61c242c448218b3e165c1bb882110ea181c1a488af1196216c43ac1a7034a024242dc1a7035206ac1bf91f90d2a2304881824b109a159c45690dd06be4a1c39d92df116120863818377069207c40d381a90b520694048837f282e1f1c34a824b1042094c4774821834a069c048859f247a165c305861f002a008c317882111fa114404680c0904306940d380910b3e165c30580150046023406086bf0f411f1e0d281a70122167c2cb86068f43085c10a8e4a8e0707c438187a106921f1c0d381a50e1208546e481e11e711e861be8703835206ac19883750692069c2d481a50122505c0d281a70b0e02442cf85970c16181c8fc87a10fb615d4381851b0dff1bf437f4703834e06946df46fd8d7e1bf20f8d10b10421c0c1ba85a50b2e069c0d28091097607c2381c34906fe0c3443a88af10b6069c0d481d704d613e40f68253121e375c38188ce90b723d42cf81a7035216a40d2826b04a6243c42d88ce90eb0dfc18687c70e1206bc2cf81a7035216a40d286bf125609ac12987ef11de216e125885b0dde1b8c6e3485b834e06940f081fb1e5e1a4479847c78b2e16a436981a7034a161e3e38586906f037c1244821a21620841a4859f0b2e20dc1ba885b261a442c1a48821106e0dd442d887510ee232c2cb85a90da61afc04688b50c024312437c1a7034a21ba43bc1af0707069c0d2838290eb0d241ba808d02da23e430085831212144c8554873834e06947c181d71f89216e42d886c8fb321d42cb81a70b5206940d786d30fb221be7c381e31e69216e43a85970b52069436981af0fb23e4a41bc83710ea0c141bf85a50b2e069c0d2809109763d140eb8f9e906f069c0d280910b3e165c98648219042005401180e7018216942cb80f9020a20dc328885b0d2239b40d381e31c99216e08281a701f239340d4824b1ce208ec0ca88e29043005401180e70182208441bc0f9020a39ba410c5a50b2e1944a5f881b8aae4cb2402c1a903560d2c19847ef921e1afc4f347db92121afc4f047d9914e1afc43a47cf8c9a0d4ca6947cb86ca1f261a6910a8f8f) (q (ReplayFast.packedGroup 6 0x440442987f9097e14144a545218d6a1c8c30f935c8903154c1c2838b0d7a12fa21ec4810a4216c4a09856f027e1b644e4854d087a15bc1c5838707124a0c27f848d93aa15ac4008378887b120429085b110da26744f4848d087916c61a3856f10d621cc2c192830e8e1f3c2b5856d13a216c44c2487389fe21c62a983850716440435e918e90d715bc36c9413027e154c43589890b622714436c747070521ae36c8387250613fc4de83790ad61e3c3ff484b8e8e511a290c48112be24fc2b6838507160e242a987bd0fc2148449b8475109514862a9856f0aae15f436c84ff0a42251242dc56d070e0e2432e94428b630e141c4848d0b61120634c8481127d212e053843e89031a641c383890ada19dc4ac865d090211943b38863221e1b844a548078ffa1fd221ec385070e0e24403895f126e24fc21e8958900f0e2c1c383891096216c4ce89970ada19742328553100d216e1c283870712401c0668551014e10fc3f087e90ada119a21ec54f0c4e19742b6843d239a1192425c385071226e44c285b1136513f61c583870dc213f23e9c3870712222c43f88a10fa6210ea06865d236d2086425843e900b0e2c1c386eb09f91fc642f925a8fdf154c86647db8f9e4ae44e247d993120d1c3e747d38fa61f644cb848111091f6623a847311411f4e4c289b3091a222a3e7c38b0712152c3de93de8f9704840bc47c9a19a43823e3c42b0b3916c631385b08f1b0e141c586bd0a96463c99444c98eba1322290c38507160e2435e90c9101113263ff878c898b131429084c88eab1fc43aa47a78506323a3c7c38907161d723c6c6e109e91dd62ac87348edb15148d092868e5b054c979816f01ae036c2ce47098c8e449a37fc1e103da3cda22ec0df0499005600a845c802f005400b4633802a18ca022c0150089181600a8604828b00540a2449b802a126a356c0150d59175e00a85d682b300540ac45d5802a17522d9c0150b6516ae00a85aa8b4f00542d3459d802a16722cac0150b2914e600a85388a470054291444d802a11321dfc015077d00a600a80288bef4dbc29b93f483e3157ca2240158bee07c410780148dfb077c0f58db48bef0054133826904a617dc43e458b8a8a144c2b284770b151bbe1da907a8d07146406945f78bee234a33bc56f23c50e461c88ddd1e7207a47c546518a8a484c901464984fe0c6a31dd3290c3b213486e92908ba30dac3ab404b907a012c17345ad8abe1cd22d4c1b30bb9169603580410b9e01622cfc07707a1165e02391bc8987153409584c28b13151435f8843224513ee2e085bf0e5912ee18686f088c70ac4204445d8166148c2ce9424888b08b41ffce3d08a10f060b480d50dd90de62b584fa843b000410e40eb86f203aa1cfc567251d01560008054871b04ac435423b80720ffa0f2c48f03c906ae1f585d083530d2c7a841a586a20f020ccc55f0c91008e1938022830b00043e94099888a02620a4c5c52845030e31d861c806b15ac85d4023865e16b200ec3530c9a482200ac4bb002a08ec0d54015803a12ec0a4801506960d3c01a85f7073e008c0cc81850f1e47ec4a4813f122a0bec377402390fa06140cb8898802b534c32381a9034a08a400a8023018611742fb8034834f1d1ca244149803a12ec0a48683034e1bf4474827710e1069ea2c80348293069c0d4831d06960e3401ac8d3032e0614471401d8976052400e803504be255a01ac26308c606ac0c2401d84b612ec11d81a50b4a08840a4801d12a224d44ae8589069e0e7c49e89490d7e159423880348b13534c30f858884770d4c3284221817a4e2200ec4bb047605242cf8597002a00742d4925d030a25742c185190a3a1b448aa8943125e0e7435e82208b4b08ec11a85a50b3e069c00e802301ca19dc11e423b82921bfc3a581ab835206ac11d87568dff052437f8353069e0e7c3a6818512ba24f40cf91028dff0524a6986510c3e1d340c2895d0b1348c442690dd0dfd05261a594d30b12512434b81a7035206ac0d281490e120cc22c4c34b29a6187c2c486830eda48c442690dd04ba4694444423d847a3abc11c8fd08edb1e9c453826513cd1d5e38a94668dfb069c28687a728ad12ee0f888b30976096c43685f711591bbe13f94308d0716942cb81a9034a08a499094d28cdf14748df4463832e27621c1c51d0b0508ee2cf85970476181c0d3838303ae07bc7e5423b8cde1f1c18e858908c6167c2cb85a90c0e17dc1b4823b0dde1a0c0d381ab034a07bc27c8fc902ce05840b682c11e0e1fc439384ed29a621cc10a88bc8cdf1f1c2c48369062108ee2d2859f0cde06940eb81e31f0a1bf411d827511d11a0e2d2859f0cde069c0d28f331e5e1bf4341825b11d11c0e4ca81d703da372a2c4c59f0b2e069c0d285890c0e1c0c384c37301211c0e38a880503e116261a6837d0b1247dc1b085a50b3e19bc2cb81a70b52069437786070e061b8c7ca8fd703ba431a381c8d10cbe4b122c4d1f70b4a167c337836111d224a40e181a71fa219944d844638b12118a37fd1a512790a8e17b827f0545194632294d28333520c073819925d912ce1a984b2897709cc13488b288c70054011865108c612ea37ec9570cbe234a328c1a9034a194425d8353045119460d481a5069a08a40f845898e2a1f2a231c7cf01850e7e1cf88f688bb167c0d481ab0696) (ReplayFast.packedGroup 6 0x13f41c58a1314fa0d8c2b390d9144e0cfc2d889fd0f1e2a043b691030d7e28e442688530ef2054c18690dd0f5e0c7c17686db035e0c1494e873a8f1f16c44fe940f04d629fa2d8ca6d06c643645138567040a263c8f78a3905ea0d7413f92870dc61db4430886315021edc3b3940f28ba0b3c53f8a630382197437c80cd0fad0e2e53e838b09fb065c52444c98cca11c48d7438b871629f2263d11522264a1a1c5c56706ca4364513838b14fe09644fe834b0ef2491c51c438b86ca4364513932f1502440c42690dd234a29b21c4c6bd14e905fe0db8f290095029605281950a8e0e2c1c492fd02fe217c94388951242117c3e1417f814a151c28484c8814b05fc05289530326096c133889b11ca230c1c3c36b0c9e037c22f820527d90e1637190ea814b02941c2817f139a132427e84ff0a1604fc4bc808d02ee0c343e7438582fe273405283851382154c2a889e313260604492835d070e16c43e984ff027e25e404683a306ca062406d872883030d343bc40a582fe226c0bf89cd02fe02942a989e30aa2264c39989db0dc226ac42d87ed221d02960bf838b0712131c3de87730f1e1e1442688650f721fac3ff89cd06ca26ac42d89db0fea230c1a180a5030604843f792c9121651cc492835d0dd651bc13f88050302196c33287bf027e13fc47281ff02e6092c17a92648fdf05fc3a187ef10d2278c49288e522060c349ff890a8feb05fc1a587790f9f1fbc49244c782fe1f3a1c2c36502fe0e1486c890a870b15340bf86c1070a1fd440089cc88db03342364385870a0e2c09584c6901314c425681370b66063a3f8c09502e24e1401e80288f9f15b44d5477b8aca241a281c47d0aed0e1e2b5838b070e1fc227bd335088e17540c4444781b6111a240d2f306ae111e06b8028887b0dac2d9818886af036c97842d380da1dec8c5423983860b4a0bfc35702fe10f42a682390a06211c27b42398ad61e3c3ff83570472504c09f880523f6246a21ec43d088e0d5c0bf8387071215343e7878f0fd6269c2338465019a196c33288e106c64544857443d86ae05fc11c8745087a05fc2a68480888f05fc2a6844706ae1d140bf823910ee10f621e89748903141426444478902111c11c858309fe05fc2ac88711301120641085810ac2160c27f84c906ae05fc1c58389134e11e423789d1131a202439987f909022752410c17f0ab2208421ec43d13a920862c184ff09910d5e0bf835704720e2c1c389311296140c2b591fb122e1fc61ae86eb0fe120061c583890ad61ef20c0c38b070e20820bfc35704720e2c1c3887d0ad61b840bf8931106a142c2a984f512be44ac430867712b2443c49f417f90fa1b844009413027e13f4569855328260e14157818102fe14640af89c9131238ec76a8449257521f6400898d137a155c29748018aa2200441a4877906a13f4423c13f282520d61ab82391262252c28584c8900320d42b79413027e13f406989bc89fb0e2c1c4856b100213f241ac55109fe20d4264c38b070e0e242b584c8906b14644de44f78ad613da3e1c8e110d2269a3c6c7c3108d10f6288887086af0d5c2ab883510ee0d643e989d10cee46fc21e878d13a913de1c5838709ed0d5e43b835706b21f4c4c6483590ee0d6441a87d3134d131636084c48f1b14443c6487784720d5c4b1856f250613fc43b897490f31d0440e48758b3a00a41d384dc906b11e441a486ba6f2217a421c0490f3520d62b683870712210a3edd1e70796163c00783ac8fa7142c3ed43578ade0d5c3e980d286af15bc3e98357106a27142bf89c90a9e064c4488f6311be2684434c38b071221aa2bfc5590afd20d63e98869106a1e3443b89d4906b20d42b78357047214444be867713024394994891b109a4374808896a906b08e44b7850b137915fe3a0857e90431e3c74647d389fe0d5c11c838507160e2443b89d112ea10f42a4878d13aa49744d388bf0ada11bc05788208f9f15b44d3443d89fe146443b89bc86af064c33c842f06da1f3c2a88f630fa60d5c21e856f21ca24744d387ef87160e242b590cd20e910f61c5838908791f4e1c5838911b60d6421ec56d0f9108e621e8275047210f42b787d30db226e44d0878d0a0a269a2d8c56b24b6200c27e42398fa616c42b78623087a0e1c1c4856d0fde23c48d2866510c2218c3db876708da03348e9927306d204fc49686e305fe08e416947ef8b6215bc36c86230ada10f41ac838b071220d43f7925a906b238441a89bc8fa715642d8856f0c4646fc33b88eb09fe27441af87da8f9f222c2b687d28b6314743e785b110e921de1ac87da90eb21a445447db87160e1c3ed48738dc21fc69f0925a8fb71b8492d856b27c11f3e3e785b1832610f2246c75d0fe110f62d88699087a123445487cf8ade1b6444888710a0a2252246c48d0ada15ac4d3448d8b621a6480380cd0ade188c24684ff2506160c3a387db068e1f3a3edc3890fb512362b785b10db2188ca09813f0d3212323edc8f1137226744f4866506be1f6623991928f9f1b643e7838b07121ef43ec884d0fb512363e7838b0712123443888df134221ae8d2856d219912361c58387071212323e7c5530a9a272227bc78f0ffe13da2d8c43d10fe15bc36c89451ec623541c583890a9a16c44af867712b2252c2b590cd272116c62b786d9128a15341c2838b0d7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x236a471c56713161cda46bc48308e2122c52948b98916224a44bc48308e2312a443c35f291521fe193932e8f73456c3dc485b9f6e077c7fc481190b62042433c04d11711cae007872a89930d7c26447f586ba1fd20d4c6970351074e01c81d2814b0184052427991ae039c13c46e588e2219a36fc6df0dc9178644388968b770d4c43f42d388060b4a11dc5bb047511662b68458872714041c940a58bc2029235bc36b0d6d23861a986450e6909461288c1108ee300a128c48304a1237e313946a885b081c104842c91bb148c08648db86be19944c5873c91b329c432f8a0e91af235c59782711519235e1328257158d235632f8c2290232044521427984f24c241368a96866f0cfc19b48cb86ba232a469c2ad214d234632e8a0e919f53d400248cd80860ec2465c35f140d232688293330455231e76f8edb0e0a3b1a461c1fb03da3e2a433c565248512e625c822885170d84145466d8536379a16cc8670fae0b64336472b8026222a2cbc2050696165a31cc72b0c723c82336c363040a1d5c336866b0e9119b61b1820506964864198866d0d262432460c647238907260e487d6917f14a48ff45918b2206f245ec32b023e12e23cfc79f1fed22ee117869b0412544a45cd20f15961cd201fc043007e13722cbd1270b2e08aa45bd429045d22d602194ec916708141a59257224d1e562c78794916308149e4808f00824e62457cefb0459078e6cf81e31b31172e11785cb04511c968908724915b0fec1f78dec91572f145e08397177d22a623e8a44914f14ac99d48a38aca10842388466914311f4515489f943e11dc51145d1840a174236fc47f0dbe12546244445817e111244ec043241d19ee849867b2135226e2ce84de91331bec8524897912e11f42388a66912f29c42448a5e912b106c20a85c30761224e539847114d122462448a428c37186c04e842c911f2c4417d8afe911b477c5c486bd1701222e147859b0de92226530847114d5221e24a847f09163182379d2eb03561bcc80e488586b20d7ca7b4883a50e2f0a440d28717dd21fe322910890fb0c9c9d984b890b711fc2458c1090970c049244835a65e19143a1872f064e08ac1bf82b1282920ae94386e305f643fa410c3050bfe3c9a408c471148920368d28a448feb1b8c8e192868fd752ec23b8a448f1f02a43b987430e8a0e143c7827719250b7616e828b0b4e092a3b9c0a90fd615642b791e1070a1dcc3f580a9070a497443e47c79ce6397c25e8e388bef4db49b785f729ce1f1a27ec50f15d5098687a84b306a6190c8848047036a10220c7c51b27e902a61c280a9031e09a457b418f831e02a41c2826106c61fd442584fc8feb02a440644fd84ee325a130c25d16c5063e40880a9870a216c3fa80a909fa0d8c0c791f9061a12ec13080f901fe15bc40d9481018e3692130c2690f7d063e1c287f510e102a613081931586063c0548c1e90171b8c5e3477390562082130c77304c11fd642d83850fea0d2c3bc883506c6212c43f80f901fe0d8c425834b23de4af410287790de215bc803941327065204070815d1b4a175405f804910160b9c3ff8e3090ff09dc43b483590b61fd41c281a7106921de3718bfa8feb1fd42a9887710b608141c291fb0cd2063c5e38c1f01f23054808885f0fc6213c22091030c3e4dd45c1487d84e609dc6184877870a09cc12e8b2a90b70e1442d878f04d22bca438c27704d22bd2434c19515e6095c5af485b8fd60e143c7825d16be4af45d9911106961de45fc901118f520d612e827716c1104e2b3841284c32a4c1308ac2905709b41388c3090432b0c13c8af490274e6c4304811870a064c619480d8f1e3252405cee72829201628e9282831f15bc1b591fb031e06345e380e10baa307c808885f109e43a488191010d6a2e0c6138519102502a60548c14887f0e5c21f4801826e05ca3ffc6bf0d7a2eaa3f5c7eb0feb064c1c247efa34a31ea3f6c7c3246d1fae1c28195185d1d7e3af87b88fa71db458d47bf8dc62ad2389c5ff060a1c4a3d4c6e32a55199e33387a90f7d0a2e38b828a8f9f047c01447c390561efa2c6d1a518f90296052858c8ec302943b047bf814a202a3dcc0a510191d7e052875e8eb302943ac46638dc62fa231bc5fd0e210b6e1b1834b040a0b6c8f741a98b7e0d2c0d4820510ce143431b85eb26a20efc38b82dc89a3107c22941b586d6191c1a78205036a13449a6890d017e169c9bb86b6897f0e5425f45df8cc61cdc2ef84648f6709fc924478f832a0e12290c5210e411dce13694a089fb09741348a9287170a0c9d54389a58e073403a8514870b0e2c1c28a490712289c3b98a7f0ade47ec51c83590dc613f443087b71022098c09f859914250e261c48715070a29241c5856f23f628e41ac82ff0dc61dcc53f84fd10c21edc137826313fa284c877836b04fa4d0a3b9c38b0cee0e26540838b0aa647ec51c8389144e3d8453645b186d619a40c6814d0b650e26540838514920e2c2b791fb14720bfc37183890b62298c3b9855514ea440442690dd202229b23b9c38b070a29248fd8a3905fe1b8c1c4855314da15b4808842110be21943b9884f09424e3488086b524ce29d21c4c4ff0a320e2495a45b1a5060e2a1c2c38b0d322a041c293d5144d0e161c59103109a1ecca0991fb027e28e41ae838489fb4384536438b94fa) (ReplayFast.packedGroup 6 0x2d7c05186f904fe50c40a180ce8b4f1d0c25fc37f10fe1cba211c20506c622cc3ab80130e560a3c88d850c858317542958529031a062c19280db088e175c08f402b909625341a8802b27b61ad432194050e660b045628aed06b215341408af28583212c4a6835100564f6c36486cd0d6a190ca028733058230a42a6896d097e221421142c1929a00ac425835127b61b3436484bf06b22534425835100564f6c35a8643280a095416044bf81be0dac32785a7021e4bec04385d485832d641608b5e88470a0461742c18a9a0a062b585050946496c246885f083e1fdc25f9304805700ac425894d05022594562402b929a212c01582818e864a92015c26710960d444b68bc90dc60d749e78c170aa20d0c49f80e70e76217c3c3818303361e4c140831b005630ba140c1ff040224bc596402b8efa04844a78351052209f41408129185204b4367940500564afc16041298dc60d7439d88612256154496e848d0252050c211875892db0a0c979815306ae0c2c06b894112c750040b7495f867a08044af484b929a50dc4258aa5158a0d6457986e104b6496c54a886108be193c3db946d156d212e4a6896312da1d0c1a690af109525b64b88963929a50dc4b19439130e2f2413f833d06ba4f3c3718989165a193c09f896d05a1262637193cf06ba26224c3c963287225344b286430622261c37893b9035e3d2a4c4c88710be4e724b1c45f04a6258a4c3d1db291d261606c92fa85d30c7c1744983851204c493049819fe640041f08de89097094c58547b586361ed4425497184ce2e124b1c9631659255e24d897082af0da41ab8157031125364a68957186a260418792bd16ca260c5ff83010dc6320433986f1202526064ab8bb915f20c144c18bff04fe26045b2864f0ede324a4c0c27f0dc62604425498392ae25340c08c349303221c3da495792ae0d34a4992bd236a1de417a826b154a2adc13f86e306ba2b9440f88610f6e0b444bfc13f0c9d1f2e3e5818282af055c24d810c92f708044bd497d910e217a4abc94d12ad25ee2b6892292f3197ca2744298852245c2264977a3b64abc22a446b88f211aa4bac51b07461ca23b5c38d0ed6251a31bc50b0c6d25c62288453074e10ac014486b84b62c2a1c5c30b07150a964b8896510d619144ba82a492171eb4485831a92eb1574322892106560c9c10384f701724a4a152c29128720a922c8c5910d3525ce3d582a2854b4d3c19a93b926fa4a3442f88610f0e1eb43db82a517e624ac5ac490b83fe242a4b8c86b12e22592152c12b0d823d948b582a492e30a441a9864506ae43940a992f306d214a406b88e1282a0cac4b592f5002b005494984f692df1b8487f93a092d748540e882f292cb25ac4b2871512de099c55b8aa506a20bfc327836b01be2bcc09f943104fa172c198496f852250e41338ab704fe193c3b78af292db1ed43db831b10c207fc39f865b018925ae22f896584b6258e1338a9492bf199401a495d8b3a05c24aad4e90305237e1b493aa90d721ac60b8c7111be0e1c1318b4691bf31c41378ada90d711844358c35186e0d1c95c884d21ba4f3ca468b2d08be30bc83a8bc890d711844aa88df1932153c22f838719262ffc9b0886b20e9237e1c3895d0a9e237c42690dd281a09bc572495d84de2bea4aac95512a525661b8901492ab11844aa854f11be213486e940d04c62d424aac26316cd11864aa895908c2256e596825f1869256661a895784d62b124aac27512a611844a6495384b62d924a8c4a3219a51ba4a6c27504ce2be21c5c3690715252e06687d89293148c0844947867e51024a2cf6524be0e324a1c08100511186327836b01be05340a8846092170d4c48542a382560a8a4a0c12f026a00a2151c6c1054524fe0578ac4927b0bec92c49398ad61b8494d8937a25a4452499c4210cca24ca49ac56b0dc24b6c94d40b188de1b8405849338a921b848684931871a497c7b3446d8dee496a1bcc3b50cca0de427a813f0a4a11b4939419f833e4a7a3ecc4210cba1f6247dc7f7071910fe2b492e285b31524210846f087d0a2e102834b05b20a2c2cb869311f616aa497c36b0cd524b6090913e8a4f3d9c251852692571b8c17d892304fe486a494c55509bd249e291822c923324648f34925a96645b435045958b2a44d2246c4a30919248e19f87c092430d4c39a94052829247e9df9414923b0d4c32585c10e69246e816908107e2383a161d1550586527a48cc6170bde45341264917883a17a420a4649868219221dec6e70b110eee1dd83bd0ebd245623e865d12271b844714911964a4694608490f841600a2486d43718dd172e10585ca92031e143c489010f7909e613c9306921708aca108734921311c42448c7c920f0d3c102899921dd24161958321057924063fc843091ff0f0c8a748fd902a205c86e884f20ea27c494f8a3e91f7072c28642d58842197416a910e91f30d94102866a8faf150c472466b81be4fb432740758c9e188c29a80df06d61f5c8a282db00ea19ac37a48f788fe318a230d1450a460d4c88d846091eb0e5420a48f38b921734a8140dd81b2037401445cb821a043c01e80c885bb08148af85cb00020b72478cf27224523be057842108e21afc95148ed8e925122397c743069a1cbc322822f260208aa475d40b250d23a6238841291cf144c2bb48e588e2)) (q (ReplayFast.packedGroup 6 0x1424388886b11b611c45c5808d2339128617a8b710a121c440e18fc302da467203fcba317362dd423886e300fd11b65be856716fe150c2388421234a19944058b82833f0dec0948079094250dc164819f153e19943f6419f8a8e0d7c2b382010686067c23691a510be2184432831b22561f9c13e85090dc221ac46d891308e22e645c59335011a146c08781110e520124223446d972e11b45d4419f97462edc0cf8b9a894301e41bd82c9286e04a42a384a1234a217c4328787109e1f9c1298aa9068e48c4390911510d6187c35a8aa110ea2a6a250c35f153e2e8c5d4820106864e8442f884f063648c488a827d0c3e2e842ad933512ad0b2604080db021d01e61bd8129032e159c2a3807916fa2e0c28493a110ca1f9c2bb847116fd01e62a3835f0ace1ac45bf873d10c2219489587650fce21ac5bd808d17061424370891311b62e0447383a30a3612843948415083a54241ab80790bf61ad43788b6b05923f0a405c85f10c64bf446d876710fd1ac63328b7e86f704a40ca8197143a0dec1a58365070a0ddc3bc82f50976286c1c486e10a124e840e188611f861d940b6919d0e210dee094837b032a202c515437b832a04a40cb8a1d070a158c4f7835f0a8e142437093a110be21943c3884f0fce15dc3588a2d0e661d0c1a68a21018e0dec05784bb1d111ac64f783430a8e0e142369115246243a45108a250c3e1ad443a8432851f1ac4147480b901609644f7480b84ca095c55347d58242450a248d3a50a2910ce44f849108fe2e32094c19711d64f54094443184be2fea159cc7704d62b8211cc509298504a62b881290ea20e2c33986f102fb050c86a81418cca2352094c38b02861bc409491a510c21edc0a0813902fa11c423b82b304a22f04046851b15ba05c417a813f04710ace2ba85710eb211843a690b70a36094c55d417d87161bc40948141028615c40be8547071624b428491a510ca1f9c60a886b09923024066868682fb1d643a690a482871b844054141a34a218489585672952151c49684710282305460986e1122505062b391a510c244ac23081410dc2244c1298ac08283094c561412987161bc41af85711786307c44185470a121b84209885f10c21e1c3fb884f22561d94094813902820944046851b02e2070c9588fc282834e0409c87590ab61d3461290b72462146c30f8c0512ae02040a8816f1c660bd41fc87108253151c60f850908261b8449d85670ae23074251848d22024a6ca4c8c25027e05040a183510502094460883d3086210cc0be812905661f5417a92510e210a0632193db0d6a0a02496c56711b6104c5e149218ae641d45e549138a8e128c28088e7072523ae0cb93d5032a151c3b986e127422184432912b0fce14242b38577148a20444358a4111ce1284251935b148d239e22c84f4915b108497e887f89ce119243ac55b26de0e8c9b68537125a138a435c56508ee239a425c67322e11b5617f86d49083142448947ed95462a7428486e10a861fb241fc0bd0c8e533c110483585fe23aa3f6c47111c51f3e37088768f6b11c42bb4461817a0d3c32384608f2711f450746d58dce1b523bec5090ee51dde01e91d88eb30d44367941110391d5e3a694088e6f1bac83a872f900643da366c47d14e50ffe83a8a36852b184c3f6421b817a191c1ff822080af154c19e80af04364a7c426885700ae1da414a46c98d7e1c3c41f88410ffa213c9fd46038ab621d22f8c6051306126a0f1c1e303c207ec727421b8c5e02bc10d929e8a73021c0b387ce854b47944bb41e9829e512a0edc1db1b8a3e1c0f48f3483eb108c15241db83b607740fa8dd883b73f1c0ed8e228847108c456891a88470fa41fa83f71be10e3e70794b507c637f2152d4f31c1908264ad827512a500aea168110802b00ac1a984230c8a005487a82212416082407482a529aa14e4158814b0c0612642f8808d27450a96211802b002a088432280e9009e102487a40158056108c1a9883500560e1c0158423002a53541528b2d182e30a41af8c210ada24cc61742b3830604840b9816f011a147a152c02b08460054a6a864506a60a941838461016602e416085d511c24ee49be928d10c21d9435a870d0e1e13fc1c78177056605c21c7c08d0c020e3a230c22d045e06cc19382070baa06340c4853101b6250445e42a58716005601583870056108c3228015110a11842eb81ff054a2cb45c28bc9067e1b8c13f87b488c30054a1c82a5165a2e145e48c290dc609fc92492d5128d0a96152886a802b00ac211864508c2175c1958327040e0d5c00a44618056108c322835302a643941ab852911c24bd4a0a832b064e25aa0aac155029e148a211c461084600ac32680bd045a43d44b4838187020442211c02b08c2512423093d500560d4c2308779084602e436486cd040a0d8c11581bd0b1e44649ac46cd8d9200ac05c80b306a61de497785d526fa14540c68107258e14a439a9415081207fc39786cc8d9300ac1a98779044a0e1c05c80b30baa4df428a8107258e1b24397c6f1277219cc4bc86ff1c5d175e2ae8920884700ac1a984610ef2108c2eb46cd97fe248c5dc45d780560d4c230877906da039c977807b26fa0bd40cd87910eee175c364cb6517fe491c5dc45d7a6fa1bc49dc867301ce25e439b8e8710c61d9c12f897926fa2d1c5a88b1d1616) (ReplayFast.packedGroup 6 0x4eaa108c10b042201e40cb82a7034a0ebc5608c1d185a469442f884f111a53c21d7c197025613448d2825310be26bc1d744d1984a307c196c50106590a9e03c8b311652480c42987af02561b0c9608a8c8423042c0cb8210848309fc17d876a842301e419f85670422190c12090e506ae054c298927b117e028424d83950512047c09094a903061e143c490dd0ff213441af91a5054e1cea268cb2928762caa120c2110c86159c03c855f048213445558abf1586255c56044d18b1a469442f8787110e2f1c3ac8f650946028426892fc8b1b2f0c60f82f3910e4ea2120c56716222ca45938957165508462b3807904224bcc0a98369019a16341af81410e7a217c430886310ca44ac3d287e70efa08049fe8259048209f46188c231856070440e82f28efb251c5638503157d16365948b27165e2cac22bc47d08ad084603c82110ace163442f877d158e2afc23e894711b51df6443825917951d665608887178916362b3892125021632108c33f16222a345948b27165e221413f881f10be1e1c18d82111ec906962a381a4821724fc32780df02a205343ac40898176022408547598936042a0d2c29100f2069428fc0df092b24fc0874419832e2aea1d7c197159104d609a808b02f10e7e2b184a10e5d07e6418915d083106961488079034a439414192f304320c2c94b81530a62038499589410396090c1238970834b12543b98509092a0a4403c87730dc21bc42b881a50e9a42dc39783af12c9069614880790ae20d440fc830b02a6069428f41f9892a07e43be87730dc20d4424a8563052201e41b585710e5e41d443287e70aee1ff432188350eb204fc1cf4835831a243c49647fd832e20421cfd07510c244ac1cf90f727b6065435a8835148d1cbe0cb8dc08a3f0dac0c480e101c6250428f439f8ac61cbc2bb8811032a0e7a397c815032a43743fe90f707fd147e0b9816f0a3e50041428044873f2224397839e83f30a4403c81f921ca0a0c979821906164a5c0a9853101c2480499589410396090c4b8c11f12db05bc90a86b700820afa0fcc4950ee615c43a886f103f21b841d7895b8a1242da1d7c36b02da0594719818903f6078407190c7075e3f5a0fcc4950de21dcc2b887510dc2406c0fb81df03f238cc7eb93f7218d204e409907481b30364543449586920a44187895a87331c6c05484950732158c0ca8a71147a255c53c43998e3602a41cc884d10ae43743f3896d0a0206541ff496d8ac615dc0ca847d20ea28d224ac563129a21943f3896b0a0215dc0ca8495140125ae0ca89fa892b125423e89f892d3444c88049658602406a4add1b500f1254e4a98563032a28f453889578dc641d4401891292a7065437085ff12ae11f44a98a3492af1b8420983931469254e943830121e1253e0ca8a02929b06544fc89f1103e280237bc6f71f9924ee427893b032a43cc51e49479582140456144fd8a1213f24a1cfe909e6400249fc64f02a2053422f80df06d6021c2f7404b8562012a0e9c23b2276074a46ac8d5185524ee0ca8a3e8d9b1ccc3ac40d9892a1b3204fc20b01b210ac05a809e9053454c414492f87c2417a496c189031a476493d490fa4f6012445f48eb86d64fb40c448c391864eea46ac65d1839207636d89128bdf243c9f340239532008c1264249903a29ca011c249223644642f78022913f0e9c271487f821e0434040849a903b11dc52e480b810e250a00bc01702ed1fb62b2847711b51f5e17a816e8f2702f4329883e8d63021c01445218a122d82140c509165504a62a2854116b901e60cb807902520a0457f8b09160a14243588b0d286e2c3c2a2852106961de410d8afd11d22c0a290c079032e04a41408aff0d622c34a1b8b0f16121424582836515121dec58182c90f2611dc580808d021e044406b80bb093617542908afd061a50cc14482328a4301e40cb812905022bfc58286b1161a2c242849437161e2a243bd8b0305921e4c23b8b01068a151483a84c710be2c1c427851b0a411e4e03c819702520a0457f86b1161a50dc5878545161214241b2841315fa0c340a9877928660c7c11946b1832e01e4094828116121b842848b050cba11f42a388e28943262c83a4281a7aa0a021c0c38108fa2c5c943846d860251da1c0c4132646238a140c38b1622151c1408567250e219459587e70a1215dc1c08b2f08c21ac2140c54707162c442b88a8d06861b8c94388650fce2cac378850905022cc43a684c7216e2ca428d84a085030e2c588854716561424209846d110a15c414086b1964a11c4593428186a21d641408b2889432c9c4358b2288db0e2c588928710ca1f9c42f884f0ace2a342b88b2f0ea243cc598881d16524a9c1c0c47d164d04a603c8197025206545024129a7aa04a21bdc793142d067e284841282530654504407f8b36506203cc07f025201e41bd825f033d0dee12f8ba6833f159c5da8b9d0a121f5a03cc07f00f20dec1b28571070251241a580bd033e0dda1c0c12900fe01e41c085670ce611b423e854711b609642848aa288db469443287e710c244ac332856706ca15c45da85470a1221ac370807b1726244c25d8baf0a3642c21c0cba704b22a7a0cfc749118243d41c0950480ff0dec0948197033e086c23683650696151c3bc837707121bc417a856706be01fc370873b10c221943b287e70942))) (q (q (ReplayFast.packedGroup 6 0xdc02880790a8e158c375907510ca1f9c21283810a422a5c0d78f7e870314241c045418a120842212c4ff0a3615dc1c0842508ee2cf2283c6f10ce61d445938b2f0dc24b82028c55b0c46193c49f809f0a0e14cc0a8814d0baa057c24d83a712ee0142283c6230c9e027c2988151029a180a094c56316862d342388b5d0252009a280d1a5098318a442f44b5834a27bc5118a210ef628b223ec8d90cca197450b442798d60ef637083338a120cca1d7c54100f23054287847c86670c142c442ed9562239455742d5869a3a8a159c305244d02ae1868426806f02ac01b81a5056625ac0ca8a61144a0e1416a8a11075e4bcc06684c914d50b5601b82b312d602ac0ca8a61015e151c4448a6b08420b5479d8a7a85ab0acc01b896b032a065c523940f04d629e2159c0370156151c0ca833305aa0e142b184a3056601e4095832905da060453488b909690bb60ca838500f20bb42b184b508e2090451a42ed848228ca159c037032a02ac2a382d506660694159818105d90ace01b81950156151c16a8333034a0bb40558547006e0b54199940f05650b561998197032a06944f98a1d1486159c7b38787102e20442bb410b8a120ef201bc0ab0a8e069401b81970216309c6328bab15d60b5427f84c116ae0d7c100825900ae3224a1b8c8a89832eac49f864f01be117c09f814d17e2042413f8e9902f20bd43fa42d598ea11c42b3877b11b615dc6458b57102a50dc22f90dd1912207c5f8410b832e00dc055854702161304284851f00f20b545708b4d06be080412c805718ee50dc63c42d58ac611c446d85771522205440b917521ba1fa45ae82d5286e2d6a260c1a517022b040578c1d073213fc2838c07011a130459484c912be03349798bc489830cfc327845f027e2f1413f90752862217c17a87870f950e662b1847111b615dc594881508be43749e3410b9826142462e8ad7034a2e6428f8b430fda257c61e8bdf011a0c340a9816f1d3a044201bc0ab0a8e065c0858567006e0e6428784c089874a8442644c18a3e11f4260847112122b8ca1b885918fd13062bb88170f0e3d9c57188db152511f65a28c5f234a236c42f847d109e31b4901890c8733069403c8b9b1746117c5ba850f11d100de2b3850109460e6409583290a3e12d401b8471098224c457444c188e21224a1b893115cd10965a9943716a900de095803716820d7c31a40378256128c2808329067e11dc23e852706be469442f88610f0e1fdc97e81a322563d9426184c1084a239c35d86c5006e198a293cb4b286e2d22263cbe5286e2f8a25ac50110390e6628f80788217042c2b3839888d74bcc0668c151656132460f43ff98222f0455e897b16490e660d28b83182a2b0c60f80af1ece11c421087850f161e1c3de87e5102e032c25a857682170e640d2810b0256128c280856307fe11ac2638c11157e24047b344c7834a20c4085446b8aee236c40b8c11157e1e1c7b344578b1a2afa1ffcb25151a149c5934399834a042c2b1864f08be04fc39b8bc11786149c555410b8ac601e422f8b7f12ae2daa055c547032a042c055850907090cce0ca8501070902ae0cb8195021602ac1998a470e660e6453d43af946e25f41ff4399870a069451286bf060a4ada199c0ab032a042c0d28399075e0bb61c284a30ac60d9422b830d02a61de418f833305da1b6c235812b065229cc4898807071911ae2b18a2d144624dc48944578946158c22b812b065229cc4ab8a3e88af158c50d895714450ebe0cb8195034a2874527812b075e0ca21ccc197032a06942af87330c8628741cc8a09101a23ec1d7c4a30ee50e662b3836b070a29144ab8dc102a620d2055c195021602ac53c8385122a29aa108c47d0cba238a055c42f021608440d28195032e0ebc055838509460d9406c839902a620d430f923110a61fe41c986c309850e4e4508a22815706541c281a5032a158c2bb8817109e131c25187f709861b1435d8651129e1e1c7b280ab114a2a1c09584c1102a1fa486e92fd20ea115c97980cd14e60e4c32e846b084a198e8bf86e90f71131e5168a2b21e627ba22bc81521ba205c49d894c875f28745268a4f0ace22a43284211821608441a6877902160ace0ca8953070908460cb8195149a1dcc22b8a4482170844263810b00f20acc1d786630e7a322c3b68bf08e7b1cf43b68be72342469239ecaf118f2257c5fb43bd85f60ef2331c5670cc6140439e466386be243c901884d21ba4694331873a921f2ff41848af68e7b04ac251832910622ba45f7897d110113f6186807a8567159c263810b00f2157c39981810e7a243c159825909f9243e5778c7717ea257c64442b3a50221943f3857708fa0aca39ec50f0ace0d7c48782e30e7a217c43287e70aee248423e8bfb110e2bd2490cae3110e2fa2487c4a3106223ec940907517d923ee095885f0f0e1fdc97e8f650982107c05092769063469447d885e903b15dc47d8816898f042c03c877d098e2d741d7876d16311e9632e90f328fa2132263c77d0ace042c03c833f075e131c28087a4898f2d8c2638b1a8f4b04ac25187a506522d523d2c12b0946255c1948b208efb042c39981810efa2d6c58c8b57169a1e26284847d08251df6287856709a21d644ab86eb07022d4a3accb1f2a560e02268c7a907022d821d7c10b054f0d941868779063e) (ReplayFast.packedGroup 6 0x15c0cb887b0a121b842bb88e3073e205440b92f321ba1fa43c387e3019a496c0c18a4501270c5c09381230842198445180cb0c7a4bf404985b709520eea106c1971485082e51982f3141906860ca8197143904660ca809700ae069408c89ef03421ccc1de8a028343015c09bc19713e5046602b8037012e069408c83650e6604dc0d083bd00ae00dc0d280790a121b8421983a30a360794149863f0da6475c2cd90b70d2e3dc20d0c3650ab628b4105815321ca0c34298853314e611dc0d08a5c841714241058a3f20ea0bec539886108ee1d9452e92850d6a0a4a09bc1a5006e015c04b854702321ccc2b1820d004e1ccc1b2855b0ac614242098577147e20540a990e521ba260c29893a1143210f40559433026e0e9c2fa921509c508362ad856300f2067c5168509143653fc0a990e50d6a260c21e8531026e227a105ca3f05e628620d0c51b22f605dc01f8490823306840d2803700ae025c2b881190aea065c50e8a4f148a11dc3a694bb0dc21afc28d81e5216e42d431f91d68233015c2a38563034a046450e8027149d068604b803700ae190c0f281a1032e1faa0f2c51b0bed068632180570a8e14241cf815306d220d208cc5470ac60d642e9925a812f065404b80570bc2158c0d28547034204645158509004e104c54381811479046602b826b023227e20d0c5e1018e065c5218a4d13e62914057862b034100fe0bb803f02f9068632e8e6f11fe39c204bc1a106ca15c427e81950a8e025c02b8a35023228f20d0c54700ae065c0ca815d948a293408cc5091229025e2a382c5006e156c02b81a5032e06540f2836504b20e8c28d8297067e082c9b5815d0232025c0d0914708aa02849b981830a621f5204bd33506ca4dac2ad8715069a0df4198872708aa539c9b980970a62180a0aec365006e146c1d1855b0ae24cfc26d853102ba0632105c1a500ae151c1628195006e096428d83a3032e07941b2857105260464106820b0e910a5e1c9819e841b0b1437886eb12b5082e01b933500ae096428d8547032e06540f283650e2a0d3436386cb041a0cc41058045122d0466255811922850a4e28d83a30ab64cfc40484da84b3151c2b186df0a121282101c2fb0dce18da0f2ca4d0f1229120d0d3ad0f0905760ae807a82fb10f4098817280c312b41e44057806e06940be806103ca06840cb820300f209645f08ab50fa60d7c02b420388be2f845ba8ab511de2fa20d0c1e500c215140be80370ac6147c03c819704060a4c979835702a6068406b89830b3a00a404381710a36094401342938ac615141498a8b0a120bb2149d29f0c5e02bc426885521ba1f949d0863d162d080e01b817d00c2079428f8079032e080c0d08b2504a62af2101c3331629079603081e50eda01e20f2c1e500c205f40d286230c9e158409f8203054a2a8a101c2a50dee2e6a0f2c0610a3e042c03c40578402015a030c17d006e01840f281970a3e080c12cc1a108d5080e5fe8bc7156a2c6ca1b825917f50796030817d006e158c0cb85470a3e0794979835702a6068406b89830b3a00a4043872d02e20bd427f851b04a215dc40a881921ba1d94370925b0e22180489241e580f2151c2b181e50dc21424101829311ca2fbca1b82ed04b22fb2149cb1716420844a1b8b1e84070cfc4428aab1622496c057820110be0c6c3c38183052e0a4c4b741e59782131c370850904222f720d0d2f306ae054c18680d713061ac4396406182fa07942a3856706ba065c28f807904fe0e0418482fb0dc64a1c49182a510be21844318865027e1e1c3db87670fce145416780cd00c2068454984c915c506860d0833f015e080c10081830ec22d3c3ee886b2362228a184cad906122d121c0cac306122caa0f2c17d006e065c83a88610eca151c28f807904fe0ffc1b282fb0a1250c49428413027e1ad428a818d01b6035c29885290b3a137c28d80eb03ca50dc1c088970a4d0ffe03c82c507fe1424209847108ae2c9a152c2fb04fe1fd20dcc563115905f601b81a500a201e40dc817d054a1f4c3b6850117d10a9601b81a5037205f40288079054a0cce26093a0854b1db4a95833285030be48e041b98ab64394979835702a614cc06b85f113060a94014859d010e517a0bec1a5006e014403c817d03720a042b3890e850300dc0d2805102fa06e403c854707022fbc28487ed17b60b240468974837301e45908b550a8e0bec371928710c221943b287e710d62cfc04683a30a3610742fd929916c505f60d2803700a201e4140817d286e159c0dc8197178e0c2456141b9806e05f42b38643286e06940288079032e0d7c0a1873b10be21943c387e703722f0c2848547067e1fb45df808d26de0e8c28d842910e906e63c38547067e221c55f850905f621ac4b78425083105f60d2803700a201e40be81998ace491c218417d832e069401b80510ce601e42b886f102fa0d340cc81b90702151c2908bed15721b8433285068a43158c32f86e10a12009410890b10a362f42283c1af1f1d0e062b1924682fb1bc43a8817c8503069401b805100f20e04a1b8643032e2a34593888f16220a0459586e1250e0cf42a3885f10c2104c3c3876508ee1c3c59184258d6a21d21c0c1a5006e01441c08b6104d62a4a1c0c037034a01440cb85710de2141c1a681990372151c1c08b17163e54ac2a04381834a)) (q (ReplayFast.packedGroup 6 0x38407185310a52226a0a0c14107010b6e102834f120e16a41144289869e4cf40a9830b0432553c9da41c98c9e188c29a82db11f105f6400817c80530d9c102834b224e0cc405f80b7051216cc0e4802886f70dec2a3884111a2285a1c0cb2f0cba2c9a196c66511b1042e0cb810b1b810a5e2848296854b0654543810b14790a5e96986bf104109462f582ee847308047c0420d85f21eca0eac893070223da0dcd2f523d9066618f94ee825339940bd8ed882470f2c756807303110426292846481d7193407440cb86be507a061c66511b6469442f88630ece06e200ec037070e0072012c205074d007603c80cb006e0094a7d80c3003a02340cc867307121bc417187a91f9e078471740cb8a1200dc01294fb0186151c065835f06ba1d62065c6e1006e0094a7d833f003a02342a3925b10be21843c38765021e044405080bd017202cc0c1812101421bc42848037069617540b8816f0a360bd4065870f258e1ad414f8365031a14a439a82251e6e07846e340c3806e0a5c01b8025003a02340878111016602e405e80a1032e030c2ea803729f60d2c066801d011a151c1b280db0ace0ddc1dd82f5019603ac08486c10a1e0ebc41588e517d1042663284c918e903ae3e98b628197159c2a38509128a04a421386e111ca162463c4025806e0a5c01b801d011a044405e8025021d030e01b8297006e007404681110ae20e6408785a7004b033401b80b3017202840cb801d011a032c2ea80250f0a1e2c3c390dd0fd21f9440b89110186220a065c0a1032e023401b8155004a1e143c5878721ba1fa43f288171222108c061c0571146032c27f83b311e9009619f85471eca060c1ff81210245007601b83870472159c01b820d29f60d2c01281090a8e15c414b9449084a19cc0ea86f10e920e2430680db079617e407580bd118216b400e80c3045a07fc226814b12461df48948bd317aa0d7c20f848c81d703ac2ff908c847308340128109167a00dca7d8bd90ace491c14b420d821200941068037052e00940848197164615cc42f884f22060a9411c420d832e3032012c037070e0092049c55d09be219c26d4025812604242898567006e53ec2a38297041a1fb4012924717d90836289875909a2104c106847716a5024e08485130ace151c01b8197052e024c152858b164e00946114093806e144c14b81970ace024c35f825129fd024e28985670a8e024c0cb832d077a2f2c0128b10877b159c2a38513090615dc40a87e921ba4bcc2358423019a0ed42108466821300dc1c38037077a169ca7d8109052e109411080cd083210a43b68bcf09922f42214cc430992312a20ccb39167e042c58943bd821200dc14b82910436065c11cc5470ace09445918c050472236a084c037070e00dc14b8291043604240cb86790a8e0ef4a7d8425019a10642148c630eda2f72214c5130b161fb429344198ace151c24184190a8e144c2bb8815102e43744279103110110961a5836506ee14540a8814d02c2252220cc58b10d620543f488a3076a13245b143bd8ace151c12882390aee205440b90dd109e440c21188db166104262b8803707320e1c08443998f261b3410d4109806e0a5c0cb8547286e159c128810927ba15dc40a881721ba1fdc48883bd183a0e6461343bd82560ef2084c197286e09442b3833f052200dc32285470aba08e447085770d6a1b2c40a8817103243743f487870eca24442118419019a4bcc08480a1017202cc0c185d50242062419293350a46109404087d6884b050c3874109821208b404381bc88472c9c9d08c1e8833228c33a86e487ff2ca460e84c918250ef61cb84c48777146c4ae432d8906150c19643a78c8a175a196c51308250886110846106590e8ea17822e850309fc140439f8dd6204a019c5050065012e0d9804a87270cac48f4381885e22e20bfd4bd02fd015e2a1805686af15ac96e433d89fe108a196c21b29210c5e0d9872a83531a440d4430988be0e2a147c0791615047608e828e85e7442445d42ed8e2a18e216ac56d0bbd024e2a38197054a00dc1c38b250ace306494088650fce3044049850918290a960cb82a51872309401b83870ae21d3c42542a5a8a600da14bc38700f10a4ea65800484b318041828f26841b144c24785632512080a105c7330e8623cc1d441a5834a085c72341a58ee23de200bc01702f1053e095832c826f0cf40d792aa824f07bc0f68e0e8247146c0b84119829e260a04bc1af1eb9024e2b2850280af15943da40378126015c1b280370f1e44f4054409380ae00dc3b9403f84fe0bdca1840378232024c01b803f091611fc56a403f80ae27dc23889f8806f065404980570232031c04b8037034a048c01f80af08e2288c093830d11ae146c28483051ca9049e378850911ae146c3708e7c807f2884093815321ca0c34298852914be11dc528851b007e094c5064127841628cca07810b14d1048e049805702321ff2049c09700ae06940498547024e048c0ca856300ae14240138413140627c43a182d4824f024c02b8195026d048e0ca89ee8127015c08c80970ac6151c1a1819502460d94093932f041a02bc28486e1004e15dc47188a5102a205c47e90dd0fd21e1c3f192f324b6060c53980cd012508362b1802714d1049e03c940f0a1212d2091c1950686046402b81a50342083405785470ac6) (q (ReplayFast.packedGroup 6 0x1c5c38c83be875f097c12d8a4c874f0c744284399803a064c5e4438d803a4fba1c4c74d01de3ac21c0c01d28f50cf600e9478866b00740588c2f003a0cf45e48015170a0d7419a433d803a00545c2845f165a0d7c19ac01d283e30da196c01d0e710ca67b18b40855b4e448709075162d02c613380b0832b1874881410b80e63c02069c4f109de139c36440b1855a02c4069801d0216065464a8f6304c62d8a0cac01d02160c0c33c874b2206213486e8263281a31ec8fd8f630d660cf2085c01d06060cd433c83590dc2496c131885f10c2213c3b2810b032a2bec1c38b66832b15ac019874b1ec61acc5ae410b8d7e1c7c344870c81a7007405880d3154a0e1c131828e81a70ab405880d31ec60e22069c6790e960d642b580d30ce21acc0ca40d386b2496c42f884f0c7648e433886b3173102c615680b101a600740858c9515e6440c42690dd070e1fbc5af410b803a0d64a0f8afb070e096c5b340d3803a2a941c3825b051d02c615680b101a6042c19c8bb70ade3d8c3418b0917462eac95691a4821715bc341810b155218ec550410b8ade1a0c7b183590ad6086c0ca863b04b62c1a069c74b177a2ed431d86b3175d02c615680b10606034c57b855323f615bc7b18ab50d06496419e40d386b215ac92d803310c21edc8fd856f1ec61a0c548892b156502c6085821b23f60e1c2b786f101620cb48df80d30a7e0c0c19e832918fe49645f4433d96ae2d8c3f98b1a865b13fc28c8303065a31fc5a78be90aa64962196c56d06522d5c3d4924c865315b41ac91a510be218442787b7220624ac5fe40b1a3f60c0c1ac856b24b600cc42f8861109e1edc058853f0aaa448c5fb892b16b902c62b586e10c6619bc8df83cb09fe146495984d70d7e31e40588c6a82171d2c8fd83870d661bc408586590dc215ac86b80330d7e3242156c2a5055a007419480150ab20cb428c838d0c6647ec1c3866f07961bc41c483590dc2496c4308765067a19fc1c0438d803a00542ac832d0a322ed43708ba7176a18cc8fd866f07961bc433f8b92865b007400a85590c6647ec1c3866f07961bc41968bb50713098c584432d8ce60d64370925b10c244ac3b2832d067a197483c83b50703098c580433d971a2dc4199c2ff0c6d0cb65d38baf172642645bc4329803a00542ac91fb070e19bc196838102160ca4085855905c60cf423c833282170cd45fd8b611912042c4b9438186060d64370856b24b600cc43087b70eca0e045ad892b17e90e0631b8263166d0dee2b780d2867b098c5a743338bfa0c0c1ac833521c2217c431883904c61a3c58d861f04fe242a194c26316710ab61568aa3003a00542ac83590dc215ac92d886122560cb455084a30a0a13d454f83b50cde2a6a156c2a5003a00541968f63055a0ca2196c01d002a1564297432995ea098c54942ad8ad600cc577826315210a9600e8677002907c632181f1117e210c93d42978512234c156900b0e02430a144c6b510460ab485487072019092600e8ac527e630da0fac1f5067a092448d83ed207109261fc94d6847f007456281af170907560ea801d26ad08c600e8ac504d2292a108c01d060e0c145c241d5803a292c4ff82551429068600e93c4833f1bc40cbc74d01fe38ca0cacba9173e4b645d8415d8ade16c20a7d3af0e41042e17d823e81b303fc71840c3803a4f3203cc01d2771015e2518505065100de610801d832e0072013c6b5070100762b8803702ba01e410280270696263c95e924f06c623ac070801d11821c2411580bf1c7a175445f818c803b00dc03c8205004e263c4758195003a0e1406183470a8e165c30f8723109a215c86e87e720ea28cc51a850900ad009e03c801d06d600dc102815d032a0e142a38509004e068414481b50e5e20442094027803a01e40ae8037032a0e142b180c30a8e0a440a7810b004e291c9798119102216cc323844480f3065400e8037070a030c06c834b0ef201e4465941e82bb00dc061871b0ae2067ca288195003a0e142a3815c833f00dc06c834b00f2065400e838501861c6c2b887491d460a5c15240d9832a00741c280c300f20ccc50440c3832a00dc00e80c300f20364927898f257a28b4a07819e8187065400e8037070a151c148833f01860364927898f033e1d0c51f8509250e0904209882b10be29ec0ea82490d6a1e1c3238874833f00dc1028195003a0e142a385710e9251742f08211033e28f2108c195003a0e142a386e10a1208442098a3481b300dc1028195003a0e142a38a4f01b216ec13084b328aa204402388410cb61ada06cc01d032a2914526865d0731030e0ca801d006e0e142b180c306960364a2487430ef228649238a3e81b3065400e83850a8e0dec196823101b22102118c01d032a00dc1c2837b0712217c3c3838d0ac6151c87a864d0d6a08c41d3924714790e9e00e8195070a0dec1c488610eca1424389423186960cfc148815325e60c3446f8011065610242c2823100ce02844aa438d832a00741c2854706f60cb42f088408187065400e8a4f006e00740ca8a0901860e149d0850910be1fdc1c68a470aba238435a830512dd030e00e8195006e030ca298a42818700740ca8a4d070a158c2a38489018629121ccc195003a293401b83850a8e15c43a888411d3e22421c4c35f065a1392140c66505010e061b58189031a) (ReplayFast.packedGroup 6 0x189c02e923880af04ac02b462f8a923222315c5cd0ee918a6379862907da0f5470046299be20f84810452da1961a2486042df8a5a0b7a312c0b1111915c62ab860924f614cc93a40d18a5a0342235c46b1832189463685710a9111ae23593d5082518962538193183111ae235836d052202c42358193094d11ae2358c190c4a47ec5f1462598da09fc17d846b0ede504a2b8c2bb08d515262a485711ec6096c5ad45718a9215bc7b1836d0ae217fc310c51d077117fe12d8b3c8ae315c42a445738bfe496a2b8c3591ec615c42b483b50a0a128c439457184b62d4a2a4c01508c218ec2b844c3802a15c2253c3850ad615cc2538a870d3229341ac84c314f215bc370925b10c244ac94d813f031a0dac12d8a16898715cc1bd85190ae5129e2a484a7149a15cc3108a792652213486e91fb098628f2310c6b30ae51526253871b0e95130e8088a70894f0d9425390d90825129e2b991fb147a0e14252c3470aa61afc0a742238ab2088a22cc74900f6240c1be44338e924b22003c6790652116400a874928e60dfc25d8007086511661948335065219e400a874f0612001c378843380f21834863433386520cca1dcc58323a215f2199c333084a0ee41c384228773005422685130f4a10ca1dbc43306f3130c8794333802a113433c83330866469442f884f21e623b4211433384c613d2194c25f01590ab6394810980920442056cf630cf219cc084863323f615bc056880507960ab458b8b35169e41d4375885f10c2213c3b291010c6e2d5417f8699164d0ab6378865d055a128c1bc8b130dd6153484e845920f10ab63788b390f5211e484e40ad815a3d8c1948b450cba3d8c8fd8b15021251bc42f8861109e44ac84c8b330cde15648808b4a815b04248fd8f630a9202b458b856d08422c6c25182ad110a1f22156d1fb1636504c34c813f126a2c82056cf63015a2d3c7b180ad02120edc593835d23f61bac156885f10c2213c3b288c516aa1564337833316690edea098699027e2d3c49a8b54815b0d7405683b71296401a056c4210ada19741ae81090a92503442f884f118a25440848f6316c6156433780ad16710ede32e81091ec62cac210856d0a922542084cf63076e0ee42528b4d1ec60edc1dc84a523f62c641ae810916ad129631991fb1ec614641e586f1094a2c5c58d952b0cfd12962fe86790ce612945a786e30a16183485444a58bfa19e4371865d0c1a42fa1dcc3b71ec615bc3418b36876f47ec7b1856f0cf2201436c866f0a3a2d0c58c85590b060d743a59007019a1f645a642d996461b5458941a3962a2d2c59286d5168502b619c8485072e10842a8885d0fc20b6493480ad0146188431290e10cba15b442f88630eba068c3b384a5094e11941db83b90ebd187608380168bff200c1ab41098dc204222fdc5530e49158e36b92bb0ac61324315857284cb099412b84a881b301e437885ad0cb20362121c34b270d0866370878e84230c1c17a82110602150414188df0432054c87292f326564a5c29880e1048e17d412194a7128225b22fbc5c30b921a822f8c5650ada4a3442f884f04b6161410281b511d64dd430f86452462122a2f0c0b92959177e18085408baf154c49e4539a93a47b207ac0f50d35135e0b08538883f5324a5341d18102074220cc40f00860e72209c4d708262ef420c8699170d10661b680b10831104e2098a2b0bae107a209c4130baf135c2b79413176a04fc3418935175d007600e939e841300741044015803a00522e9c01d0db9064600e8190800f007400345b3803a370a2d8c01d287116b600e8bac8b3700749b04597803a44e22c6c01d17f1162e00e89de8b13007451d4585803a28522bbc01d152915d600e8b668ae700745414571803a32622b3c01d18e5159600e8a4a8ac70074532455b803a321a2a3c01d1639151600e8b768a8700745eb4541803a2f2229fc01d180114be00e8a768a4f00746144525803a2d62290c01d15e5145e00e8c7a8a27007462a450f803a30ba284c01d1925141e00e8c94833700740cd4503803a30da280c01d182d13d600e8c0a89e3007461a44e7803a2a92272c01d1451137e00e8bb289b700745c244d7803a2ee2268c01d1775132600e89fe898f007455b44c5803a2bea260c01d15c912d600e8ada8957007456244a9803a2be2250c01d1905124600e8c80891f00745f5448d803a29ba245c01d1509122600e8b46890700745af447f803a2d9223bc01d16a111c600e8b2c88d700746384461803a323222bc01d17fd115600e8ba4889b007462d4445803a3162219c01d188d10c600e8c3e8853007452c4427803a2e42212c01d1675108e00e8ad0883f064c5c34419832628aa209c0b1170d102609c86cf09bd042632e83b50a1611e408443ff814e306a0f9c3ff0812104c0ee8f0f09d63fb20f3c1f303ce3cd20eccfc71f0e076480544139f3213ac7814409a00a07747cd43ff9e821a9c79e43bf9da23b841ec8ed6877b145c74043bb812a041ca26435b86b630ca1bcc3b508f2415a1adc01d186e3d8c598835b09fe0eec607856b0dc24e844308863184a44ac3b38378821315a439f886110c644ac3b3810909e90d6e00e8c33186e15bc941835b18350eee00e8c370cde007461b8557183630cc1adc01d186e15bc3418c2d23f62f347b18b3106b615ac4998c248767))))) (q (q (q (ReplayFast.packedGroup 6 0xdac2f7408981ce50dc04441c1840a4dd447541ad81ce02220d4c01d00a2030c0c7c193031e1ccc188838d073209fc2d881a900f21bc40d08261047e3aec7a541a981ce0e340bf876b0ee5063e321855f0e66039c36694df0732084435a86e306ba05fc0c980370ada4acc282877282ff064c29340cd8de239d2028c0c30702014418793ff02fd014600e80c3070214fc07386e3019a0d2c0bf8363040a063c028822b22be090c0d4801927ce0eec3788f8903f6371a028c01d0186039c1c084d10a7e1b8c066817f041e0d2c102805104fe0c040c78363067e0d742c581ad037e011c0de85af0b1e183c9ac802f0cb612842b6873f10be21843d6831b0f6e516c30a82cf0d7218c40e287c2835b0d8c89388b3043a06a4a16831703c5063e1028363069606b4115915f048606a4a2a801927ce0eec25b8331111613e20bfc25d0ae9033613484c48187030c066848b02fe140c1c38267098905fe281825b0ae90336061848b0a7e0334268850705f609fca18835d0ad6496c09f88610c9e1edc4958574819b033426292bd04a615d2066d3d509a203341c38574819b1b8c1ae84a10ada199439f88610f6e0832061c01d01861d0c25f80150992094ca0785848187005400e85650186099c26440c3802a15942c485d3067208441aa80a7251a217c3d686450186139413f82a31216157429740c3802a174c2f8848c814f15b4246408984e608c2028c4c50142029c11785970acd007600e8051094e0224209830f0679022602884a70186117c22b850900a2090423086e7067e09fc253886f003a0bd41b9835d0ad641d4a1892470f822184431813f0a2a11fc0ff87b70ece063406680e101c60b3c29884910b3a0704125865b0cae4f2c222818f08d5014622f845700a2104c13f82fd08fe01440e7841280a30144044801d061e117410440518ce6022400a801d0a12014418784f10ea61524311864f070e24fc1cd85310a5205940bf839080a31424339838708be115c209824108c2130c35f834104fe19cc00a801d05ea16cc02885fa868b0db405842fd803a0bd422f84570a1225fca1840898382007417a845f08ae1424044897f073d022623f808904b613c20e7c4c308be175c22b4089802a007422f830f0e924d140e78f471185007600e84a7080e0cf200ec01d09860054284845f08ae41d442f884f011211fc95e91ef0826480c918846100a301442cd4089803a0224254820186ca4432044c45f08ae142483a885f109e1e1c00e84c306ba08041a28553246243a418d88870d6a09f42098349057a048410b8182803b022400a874f09e219cc00e895881130e1c00a85090ad6117c22b86eb09e24a3442f884f098648c43a7859b0c9e02242488ead0c7a0ed417e8ff488bf140423a836108be01ea280c45f0a020d8403d4501861202c42784475867a129a22fc30d09e2030c253845f04b611fa0acc32b239d034e0ac84f080af136c28780570aca00dc2808475084215a4281855306d608448818249109a08143f487bd01a61194871846680af015c28185530a1e136c1a082110d7e180c0a785408c07143c87292f3023214c407080e30c0613fc95b40578a1e136c28180570a4d194635e850525691436985850c804720a401144d78102135a1c7c38f0cbe19443318dfe8ceb1b843df461d8b2654522e5c6bf0d823242170cf6300e9031628e8653011a1874087407585c203141b18075286a193c908883685c300543a4947284b31b845db41578d7e096439040df8ab2005203ac0df05c201d40ab85ca818b0c3406242e186ce037c28a82e1106d12560db91e500820442123c07f23d9031612391b506420312175c1eb03de3f7a123d1b506ce0c7c1758247092914b60f5800c8a2f064c10780e704611166296867b0cfa1a0485e44338866116484883d5208d11661ef83d9206910ce82d902707d641ba1bcd06d20b20fac812435f9fb63fa41ed8de2865b0d641af847085af109c35f844c84df39ec07d9084839306842b2825b0b09056601a80c30ac902be33c80c2806b00d433c8209039205640578007070e1304a06885f109e231425a8089813e037c32780890ba9056601a80af070e12aa057c03501be0724327800704de00dc16b8541015e140404f808902b10b5e1bc81c884df037c0e490f3109a4374a06851725e641d424741c9806a005428181c904c615d20e4c015006a140c1c3826f098900d600a80350cf21a2413584c4806b09ac01a40af8aa602bc02e403586ca005433c86910866116433a81c90c46193c26384c10a42139c2b0813f0cba0cb413f8347006a0b5c0ff81c1106d116633c801506ca1a242bb80df08b2193a348c0150cf208d433a86890a420d7c3a48125283e139a344c01511d919d633c871b0e92512433c8673003a19d42608577234a217c42792310d16427a33ac67521e6213486e91a5103e151a33ac6890cea123a344d4750a2d19d633a845f08ed19d628b90f3109a43749c846718c0e245c30646638cbe0f7c70d4661800a5394a388dd08cbf0e3c32883f507ba3802328c3f907ee24ba1c7c38f296a0fec1f290528c7b0ccc22244e18a56138231cc3e126f518de8fa90f48c533b040bd8e4e89d313a42758f1e83bb3e840ee81d8835718a437981ab13950ef61de91048c6b31943758bde80ef48d403b872880bb) (ReplayFast.packedGroup 6 0xdac8e98180835701e43ab41818a3e060433c802700a21c6c03c86f1071106061e989190cf2147c1b59007004e1ccc86c8051015201e4378817d076a03bc755417d891e129422a415986be4ba46ef83e11fb104de20d838f000104862fb839c8207040c9aa80ae8187145c01340af882e06ac000409b86a21c54057830b06d24cf497981530136528c0ac80e4815f1c6c02893d5015e009a044c397000101ee1fc83e11fd900060be800109ea0aec000817d00f6303c1a38c09180e153427a807523f6030a03dc00102fa13d42ac91bf000205f403d8c0d1812301c2a684f523f6030c0448c0f068e01d2044c00102fa19dc27a407b89fe00040be8c0909ea47ec061814308da41d203ac6bd029d000603a94730112030c13f82fb00f6000434c94130ede0802044c07b000201d41b2869928261acc9648201027e2e3c49a8b9480f700048fc80750241000603d834300ea0d949648427030219e40fd81cf000251cc24e82d701860c8409b80890f5608e421241fb8e360d347518050830321bc31e800080eb01d40c08745002a01ec38d805104e2009a0c0c07503021d1c33c80510aa60d1c0618513029e4f5416b418180ea030c1008181089a15bca09813f20ea218489583570d06314a0c0c20100ea030c1a38553030215bca09813f06ba053c49a81fb040e080c3419220840f1a0c5664203861e0d2435a9413029a0d9415790070ade007c3ef860d0baa21f4144809d066215ec28c8dd2840302a41998c5683f7496c49a885f109e43cc3418c50830301d4061801d076e01ee015842280eb47ec03d84310056108c0c0844d0a264a7c42690dd2742073c2128075000101ee8fd8513061a0d8403d844d039e000417093d5084a032c21341cf805609a4211407b8e6601ea0d7c01126fd060e370877282fb060c8fd80c3032606bc0be86e305fe1bc488381830ade15fc92e874113ea406c12a938306d6282a0d7c1830ade188c199817d23c617fa0c1c183002a05f20c1c193085105f60be851306da1dcc7b1825b167105f6133817d0846096c2128273070e10a20bec183057605f20c1c18304e618ec15d817d14a9060e0c98a5c82fb0db42b7862323f6096c59f8b3705b22ce20abc3bf02ae3b6c1ea8ed282af0f7c1f58ece823b052c15c40c38186150c7b18b13023a46945e8411d823a2efc0ab8bdb0a86217c427932905762f4a0abc0c30a860ccc33b8bd8823b150c08e91f90e8e04862c1856f06ca4e0a08ec0c306662f62061c0c317b209dc51840c381862efc2a1869917b60d943a381a710364b243598aad179e2db442c8bd28187064c51840b9894621344299279087d02167fa8fe707aa400a03ec07d2206213486e8085054e151a042d01108ed01f6881884d21ba0cb492d848280670d2ca15917d0b7e1432015c34b0ef200cc01593d501720214045807d06ca0d2c1bb948102c2059c2988515239222f41d1407d81160d9401593d528920d2c10291ef11d60384459948100fa513205cc02b004e02e48f784bb018502e60158027017209742a340b98056009c05c944880fb23041158e3d117d00ce01994fb06ca048c9ea8427289200ac3c78455076a009c23d85450dd61bc482d403386961de4a24802b0f1e009c03e85430066123c300874308f61bc403c860d212101f601382f904ba0d943c7834b00fa22c405c40c380f2029a05cc78f0de21b9c053c0ff020a385a03ec477084a142c373807d0c0211ec1da87110f1a0ff2019c5430a7e0d042a9850b02ad00ae9ea8201002a51243a483870056086c019816107761452019c02b016602e405094fb0cf2014410d8553289200541a383730696043c96385d50066030c30f8641043e48c442b8769030604840b880a70a36007c4648331023a1aac27185290319030e01580b9006602cca7d944906e60d2c115832b021e4b1c00a84f7014f19642d6858680670894804859080570d2c019822f005608a2019c21b085a081c197832b28920dcc01981111016135c29890fc8067081c195852b09ae0442014d257074d009e0008565004e00a405384c921ca0dbc29a803309ca3cac1c540338aca0e148728561283e00cc245852f06a607240a992f306d20384071817d0b3a146c458816e814f000413385648053009c00082110ba600a406186790ea25022014c5d304221c6c3ab4027804e000418885650ba6029c0fd928d094e014442f884f2462099c30f81c9099206d40e040278616009c27280010aca0d6487283850a52507c13382750916132441384a6804f0c2c27280010aca1d443a680a7070a00cc13381c90a5e0094264400186ca0004013910d0991009e9ea84e5067e009c2a991230d7e214c3d78305035e0a8418a941f0709009e00080272552122a000d3d509ca009c1b2932f0916154c89186bf109a214c86e87af040613241a59447014e073c7e685850b12081416e828b04860894000802884070c3409b8588804f0d9401384fd0b1107fe3708384804f0e14053835d0dc61cec4308765003a0d9412f858527aa01ec27282f50406090413f9431085214bc09f82b30a36009a0fdc2750ac9078e1b5818d087a14c4a5341cfa34a12320e2c5cb082506a636794aa80bb154c02e408986c619aa028c0510186007404485a70186039c00e8051035202240e485bb09660064a2a8047237a)) (q (ReplayFast.packedGroup 6 0x5840b380970b9a133c1d681e30d56135c04f81c283c7087c46741c38202163424181c30c51025e0aa81010f76148426f8239012d04ce7be81d71f8103c67d481d71ea9035e18881c9004e078c00a8081010e02340b0816d02ce0d3c06b80f1026652bc7b7879b03dd035e0b681610392009c046801501ae04cc0a58f6f03df1d34378807920fe42dc11c904e81af0724013808103c6202c29180d70219078e0e480270a3e055e0ab84ab04a611c20e4c1ef01ce0c5c0e48231062208140b093c103c507be073831b05ea00ac187826904ee139c02883410d7e0ca442987af0eca516c0f793b0865300ac88184e686370c5c0138541005609a426343178326009a18ac3d3078900061f8800085fb0fcc00042f987de0002176c48700010b7623d800085b311e400042d788de0002159c51100010a9e249800085470fb400042a187d60002145c3f700010a26285800084df0f9c000426d87ca0002133c3e3000109861f0800084bf0f7c000424b87ba0002121c3db000108fe1ec800084730f5c000422f87aa0002112c3fb0001088e1fc8000843f0fd400041558c020002080c155020101d62a58074843b187c2b1421b87fe0822032c5e300c904c62058130842f0d642b9421384ba0eba108c31f0725083e0838776815b02b401a420da3c60052104c35b149d026e43c809a840f170c20c4203865200d2100c223013502ae1b380aa838f058c1e041bd87661ab2032c065078e071a0dacf6f29f206a20c0c3e90001055e133825b0aed05562748f1d09e642a2098c51922d9040678c905f09da41ba07dc0af159e1a7a049c27304ee09745974017802e0234003809281d7148c223810c81bf17f400040938402005c075809301be22d400a925d011a05b40008f6f0c1a05548fd813081bf005406f91bf002e05a400a851d020200541a980df0126005c07587350c962334001925d000205b47b7818102ae04c43d38413285a03ea098c6f1036a10ca080c015002e497408040f18a4612e2049c0eb002e037c00a83530d06023428c8087010214c42c180f10126102426e86cb0e4e06f4098892681d7005c00a927d0c6e03aa0fac09d0219079633881a8802f07d406f80170352247400a925d03ca17a430341e5802e07d400a925d082a07920fac10f002e005492e81f482b3056400041f58a3a185c08bc60d015d005e00b81f509a6045a00bc017021d055600a874506fd045e08880df06a602f408b401782aa005c088415582aa07d4100c0df237e00520fac0df06a61cd439890f5002a15e408880b3022e132c176415581be0d4c0aa84d324d6045c088415581be0d4c08880bd022e136436781f502e2055418841f5802a1d142c141a983ea1074000413b827606a20f2c0010c1a07d20e7c485000106d60a1854910ed063e3178c2a8203104430640fb853e127a078d20f0c560eb204dc015013503661da800080fb01f42ba407b8a3e19e4028871b0152009c060807b00020dac06c802b21b2366c71b86f100f2022c07085d5031a20d429485330c7e113c8bd8403231a16b432c826f20f613ac79140d9818219e4028871b0a3e009c378874d00f23a2407d90a48183147c06c86430c8e03040c7856f004e1d3403c86f1214a04040788e330eee3ac20c7c0d90896063c8df818f01820364224807b000219e41b5880f0e525204042418f818201ec000867906d614749c1808481830364323881b0a3e539c1b5818f007a1ddc06080210bdd063e37880790a3e029c013417d828609b433a408580a21c6c04240d981b2147c0ae80270de201e40c7817d039e1d3418890a5036a078c08080f123b205846d341cf8a3e009c1b5802b014e058441a417d80f21bc428f807b000202149ff802b03ca009c32c85ad020a428206cc07b0002147c1b5800f074a00f405f8729117e20d40b2851b100a009c0c780d927fe021610881aa80f70dac03d80850aae05f20cfc19f1c860854733419f8426085c7af418186f206041ea83d9211d060681983df208905f62b79383237d02161e98919010a19e4028871b0a3e009c0be8079033d05f6042867900a2147c03d836b21b21c6c0138079097602a40be83b501fe3822042c3d312321bc433c80510e3601ec28f836b010a009c0e780a8810b436438d816d00f202a433f817c80f7060433c851f00f60214100802700a2084438d93ff005602a4378807902fa0ed407f80f91c121ddc734420186d6147c03d80850ade155c99691bf055e14643b9818d0b02058c3a0820103f619644b386e1234e1bba100c5570ade16043a091bf06d606340b1851f00f64cb43b98519055e057404283d30402366c02493eb0a7202ba100c6e103ee0dc470483b5148907ee05380fd8326050a042c3d3123101ee1e989190a3e07ec013807b0302038c1e98085011e010c01e80fc810b01ec0c080e307a6147c9bf86af007a114434b808481fb184407e8e5707be39420fdc5570ade01ec1b59465237d01ee0c080e307a619e40fd820102b21e6403d420180a21c6c10091ef035507ee2b7855703f61602100c51f004e4f646cd41fb8302038c1e986790a3e01ec3cc815903f6009c0288d9b0e361d348f793d883f7060403d83d301c61e643a0851f01521bc4370898080f70f4c1b58123092e18e403d8fe8839f01e4378874d20fe0ed40c980368303) (q (ReplayFast.packedGroup 6 0x984830411f84863c5a082c88d0cb2076a004c0090f22066a07fc0ff045e09846fd40ff9c160a8c81440338066416470a8243206503be84582a31c41038e15082fd1c2103863938ef281af4fe415f949d0c1503562dc85bd205d00c60028031007637b2019c033204a09846fb4033854600ca069c6730282308c06c9078819b0b640e78c10819717a416140c39d160bc408840bf802a009a055cff91fb608fc7f440939c32090c82e408b85323b92042c32324d901f6307829680f7527414b40799bf208bc7044051a06a416c1218e168067381c1178e14804b47cc057402381ce008c01291fb00a200cc0b186f124e6504c07e80f9020a4e9473a4057848e3072019c0510066009401180e700ae401c43681ae80af064c0118025006615bc2bf825d16620d1c8fd8b1101ce02a4341807501ce09cc06b405180a201e401291fb0ade4e0c1b2805680a300cc01291fb00a21d1c02b4051804a15bc01992830afe47ec07383830152015c0d380c700a101e6012803323f247ec02b40518512014202bc6f103f500ce01180330125014607f80f91b3900ce01280e70d3202a49ea91fb0046097413b841316d2129458f40258046009401581a0804b008c07381d527aa0d94012932f0066095c022c07d051d00ce01180e703aa21a49ea857709ce032c2624025803a099413885768047009401182770039008e01280bf06d615bc01290d9011608148f78033004600dc9c18136804b039c07c8105019a009402281650cf2054c069802b01090116066810501f20dac0c4804501ce19e4028871b00f601e43788e75018e0eec0158196808b0dac0c68025019a03e407f80e7008a14d429480cd01ce064c0d68f2b00ae19142e8821111c101161b5818d0a5214c40c480e101c600ac86c940f061a02aca19861d23ae0b940e586ed008a05bc2ce8f6d0b5a368a022c16901aa05140228e44804b033408280f906d6039c012802b281e02a4069818901860c34a1981771532083c09940d382a6030e03d80790de2031c73a4025819a03e433c836b01ce1dcc0c9802502a601441cc807b0e361b9c124820511d6021437881872902065a012c0e70ee60dac0c480e301c2018402b84db01862514255802502fd01864a0817302e20c2c03040cd820a03e407f91fb02ba022c0d386f101fa39d401e8e1681830dc40a1408b8ade0dac0c691fb01f203fc073808b019a4a0c06080d2819b18b42b7808b100a0f2c2ab836b031a057430691bf02c6366c02480ae811703340458870819b039c063856f06d606348fd80cd1b3605848fc817c81a705940b191f90de21dcc3708da48117039c063856f06d6063404581631b35022e0ae80e7018e041407c8d9b1cd6022c14440cd81ce031c8fd810501f2033205fc19301ce047c08280f901de034c1b5862d0cd203842b7815d031a1dcc1188277184609a42b48ac7040a0b6c1a781b32782012405f822b08d6187c2a8842108821f843f4846908ce196c06c911f0a3a07e409a423184ee039c3b980d30ade03e420989450d0608c2123c089182108c613982771855003e007839c845305b40b1841e83473dbc30b810e823308a415d822923f6064c08c8a3314c24ca442690dd2022297a08cc22923f6147c38d836d0232096c0d1411997c2319408c8c5e8453064c013851f04b6122210dc51f091102b6056819313ed02b625a80ad08d60a9415d8adf15ae18ec56c40ad84c602b2109c96924b507be711908f04c241b20f1cf3f0e15073641e8eb3263a1ec20e4c03500a1070e18385de834b15bc0134037805200dc0b0941282cf037c25341339cc639ac2758e3e825309d4253409f813e04a48198239210904a6125822f2079027e83190250302416204bc25f047e40ca03fc293034a092c0cf402982ce05b40b0803700fe15bc0c6836b24e647ec04b937f005209d40c984a70db215fc12d809e82334124994409f940e283c5089117143100a60b3816d02c200dc03f856f031a0dac939809726fe20148de8327063a027c1d3822900520ac408c811f8126084c5044119900a1b642bf83831d021a4c06b811901f2086c5048a450d7a05ec3328ee882331f1c08282091412291435e86651d09035e594825d148d027e0b0803702ce05b403f856f031a0daca4b409782ce05b40b0803700fe15bc0c6836b002249ca03fc56f031a0c949398087088e138408f4029864e0c74014403782c2059c030830d006e022c046802721ca14c4424843d034100de030830d00fe1dcc013816102da059c144827321ca14c49798849006e3dbc3f880d9025101fe03f8061061600540b68155012e19642d690a7079a081c831903d045e421204bc061010e0464240407f80c20c341858289068a143a030c16d0392009c046801501ae00ac187883b00c219642d6815500fe429c9fb813280ff0acc144855a80c3072401380d7061e00ac043808d02da059c03f82e700c2027c04b8845079212b4223887e813f02347b7406182ce05b41738081010e02340e693e527260d8c2c78985075a0184405409790761d540aa883b012e092c46740979f62075c7ae407f8392009c06b830f005620ec00a8081011a05b403f8247272645543aa8097020e233c006821f0496075c7d8409781ae00ac187883b0392009c00a807f27260234123816d0eaa45640409155010e) (ReplayFast.packedGroup 6 0x42e11782a120bd027e90f809f03d6077c08581851f5e08bc3cf410b800a08bc7ad409fa056407c81d845b183a1af40f581df013e3d4c7d3949d0b4901761388037011a042c0ae824b04ce08e413a80c3205a08741b8815701b20acc613401580ba005214cd137002907360e68014852f21b400a42939dea0052098c13100290a3e7598014818b031400a42818ae2005213fc2df002909f6270801481a3034400a427787720052113c227002909d6341801484e70e0c00a4271a5060052134c2bb002909963c0801484c719bc00a425d8d2a005212bc60900290956157801484a7504c00a400380060052128d2cb0029093e803801484931acc00a4247a62a0052121d2bb002908de92e80148463477400a422ba3f60052110d273002908769118014843747e400a4213a37e0052108c6d9002908063d8801483f715e400a41f98a3200520fbc5550029079e28e801483b31d0400a41d58ade00520e5c747002907263a280148387160c00a41ad8b0200520d5c57d0029066e2bd80148327156400a41718aae00520aec01502164a0c01b808d0d0605c40c082f920a60dc4911815d01120a246134171802a030c80e821f06e24084911815705ae05761598c1282af0acc60e40cd819a11ac16b8c22821700549418037011a042c3418fe9018604be0c08fd882170054941808d049608e400a8037011a1a0c0618fda81d7034c91540db82e600dc0b840d38786005c3ca40cf819e034c70b82a11c49034e17e82a32121033e8238df9044640d205fc25f04de385a059c109015d01c600a856f0c4200542b790e5179618cc28f8c3107961bac37880d2805f07fc01740618336033c01f405586c2436c3bc40458e0607dc37e40358f2a455a015c07100a9009e350869f021e04440858161026e4d1c28d8f58803b36f43434015803a0054013803504a6139c26082810a41009e0118027002a072c28f854704a6131a00ac02b002900d600e8023004e147c05f8044803b4f5400ac023004e147c0ab8023004e072c0e481d50326007400a8111021e02cc06d85d5088e25049c0816f05ea096c0d640158046009c0ea8193069e02fc040801501d60084097814d050a08a403040158046009c040802903aa072c9c08523002900760ea8023004e00d400e81930442072c0e485530a3e151c0fc821b0ada1084241907510be1d7425185252702111c0ae8029021d064e04381090bc105760e581c3004602fc0d54153a4da042602181088253495480486a0823308bc6d840cf839e066c25340a38326079c0ec409b80be133407d40938c160a74128407d8516092c0c08dea80bf03fc049405d8e8207ea02dc05d094e009c8fc830f05ea21b402f8747004e0e140ff86f1051242dc02d92b480bf017425389c3004d017601f805d068e4ae442690dd004e504c1c2907502a628d202ec3472572215441c87e5109a1fa486e86270aa21084239865d0ada017488782d5234a1be493487bd0d1e1194051823f09de017c067923b062900fe013803f14861a645348553068e47ec519838501362884187807d00ea053c53086b50a324ce204dc02723f628cc01f8a4306ba0e1434c941f14d100fe013856f06da026c5108773007e29a48fd8a3305ee09fc10994310422283201fc36d0ee6026c5108359004e15bc8fd8a3305ee09fc3759075007e217c430813f0c921edc0c682cf06d608dc506409b870a04640ae8a61013604a20aec02702324a44430876523f628cc17f856f042e518409f86b5031a08041b5874102ba283208cc11914d1084e013826304aa129c92e89f6841f382c82e80ff044641c4084926c840b290c0448a46832b08b409d415d84c6129a09dc3850097012c4f9813b13f606541b2815c832b009c3a28a0304260c4c423893882bb083c96489ee82770aec013404b8096280c013863b057627ea025c04b040a27c2025c19513de0d4438a802706aa0bfc373856f252221843db912b29360dac0ae818d027e0b441ab827d13f60cc49988519009604ea0cac1951406083c4f98027040a27c412089fb0a3215bc2bf84a704c600fc4f68211827e16620cac20f032a27ca107c027041e0cfc1088a030aa6053c8fd89f084231a64013420f804e1ad435f8003140508168fd802683f715642ca41f98a3e11da00ac0150272070c3a68ecd1cb507761b88ff48397077418481ca83bb07543bc830d063e072c28f88de83ab0cd40e5c023004d06ce1b88fe6835b149c2a0850f0dce19420c9c1dd1e9100be10e8655005d01f6013807d0a3a14643ad407d832606b40d984d9009a0ec42e18d8900f906ce15f88b502f106b61bd80268327009c74083bd03260aa415584e11251064e01391f90692064c41e91ef004e0ef47408d89094e19cc23e90e7081e1bc40ff85a28327441415c417f82fe064a0d3c10708a2186a0d0c1a1034e41a4117908a834f0a8411f905483434104811825f205d066e15382ed08d504d609a8e12832f065c6e84093812640da000c001205637b4136901c8003066c000824320a1066e6fe82391c19064e0c9902e832f3e941218fac826b04d48184193a0aa090c70841898d7e23c20c3c21515cd02b60568abc82ff05fc11782611be505fe81182a31c0505f6044903682c31a7c08580ae828b0c8418e9395049e3a5c0f4413584860a8c82b41339c3a)))) (q (q (ReplayFast.packedGroup 6 0x5b430f822f03f213fc06580eb054a0dfc0ee81e281df079c0b381e7045e00ec065820e81c3038411782a31bc103866ef82611fb100ee0f3810f099a079c0a9810f243e003c042803b045e09846fa861308b6176c0708db9033a16e430681b903b2072c019888d03d6075c12d8ddf1b9a199c9a986a500f10386a1381108077054c088803b1bd607b4a138f4e8077054c088921f001e16dc15184351c0a18340ec86590066038407a81871b7603cc01d882d105e456c3b183a10d8206c2070c5eb1b9e509c07040e38d16003a042c1e7000d003e077800f02fe067c8b6817124da012493d808501c606b2042c085001e03dc82a826d210503de042800f051604ca071c0ef001e05fc0cf916d02e249b402484530a7601340a5808501c607841308e6701ee051a0f0ce6f02f63b8a0cfc19f010a098413681f92105067e042800f20aa0a2c0fc8132828f08b40cf813a81c707ec0a981110212132c22187c4810b003c0bf80ef1c0638441258133028e32bc0f08e2d03f6038c024808483c3003c0bf80ef1c0638441258131026503be00780ef1c06384412f8e2081df03bc111826120d103be845826f20a9038e6d0817b1b59003ea7c800f01c603ba007c00f03ea4534a7c81e11f8907d60078df3246a3882007c1f51be6003c70e821f1c21003e00784d3046238a20fac1f5044608948418223001e134c84b8231a3d25512007c3cb001e479a10cc1f9048e0f2c007c58f001d07d6111902e838f1034178413d827a097c1508ece827b3b6c1178ed2817f097c8134083817e3824111905a8027004c306808280a3014403cc0790546098481340138346092408480c30ff60e740098280810700840d180af0106027e0b181070441020e124827f010e020c14083aa8107063c0108169040211ac04481550f75004e0be860d04fe0084009828f0b9a163c2c986ed09a9004e0be803d0c1a0924745846b0106004c14c813d0826063c0aa812b01123b4a041c17d020e0924745846b2232071c04f8249004205b42c785930dda07440b1865901064e4a0e3c17d020e18341248e8b08d644642c785930042025c04f93932a0e1bb40b1827b0389027e124824d047a2d6c04f8b5282fb1834124818b2232092405780c3017a083c0be8e1904de424a0c5c14b0b8a02ba0c3ce03042a36ea0bec45904be05f485e81871f1505f612f845b2181008602e802080cb116c03241178d2e099207cc0f9022e382c1258e18822f0a2c136905c81f3422470f826120cd03860eb8dba8043008408880c9842607dc0b88e8a804308c402e80cb0001004e0098021002e0322059cc31128a104a04fc2d702f9026604c8ead013e02640708163013a483c08b409f813a026407081f902c652cc04f80610f1e0aec0fc94b302c61e748b482b8813f027404c80d3055e1e0c059409d8d2e026407081f902c652cc0579169019e185c0878218813303840fd809f0d2e026404e816902da062c9e98091031a08ac1b5947e813b027c07080f9013906f600c83ca813b1a5c0fd80af0c2e062a04cc1a301c207e404f80f90d26076434b81cb015e05b40b480870132025c04e888d057e4c9434682bd0de20a1c11f409d810205a40b681d903f6066c0fa86f10c3a0a3437681c70b423cb440588dd013a06f2146c5f505d21a341a241f582d205b40fc869303b21a5c0fd819b03ea0d1411fc08701020afc71593250b564dc434685f9064a16a44c2947e83eb0204796828d101623741a2809d1ba652e204cc1f903b207ec0cd85c70da2026435441e386b63054609854b0d7a1b840aa81e30e39025e04b81f5054208bc83641f5a04a097c8224167834602ba07cc16701c1025e847809720b1027e04f80e101f21834057816783f252ca07cc2b30776227404f81f50c1a03840b4806129b2059c11f80f91cc5059e72f80f981f2059a161d05b212208fc81a42bb815e16fc88e86e100a10ace07081fb031507d607082af013e0acc05781690575026604c81f525cd0aee157809f01c20acc05782bb0caa0724393808702da4afc15f8345019a00b215dc0170e960abc04f82b3015e034c28f81d10696005c75e82af01c20acc05781f902da44341929371285a024204fc09f23d21e3c3ed8f6f29f20ae637080ce81c30aec30680e105710aee0708697057306d403e4231834601f2070d1050b923d6444e82bb057203840e48375115e1952070c89d057252cc0fb823104fa038215cc69705710aee778889d02f10ae613a81368567042490742b18dfe13e46e342af8d2e1832155c15d0f1e0364144905084731a5c88e415d85ba0b5c01f410b8d2e070a03ec15d02150006000807d000208e46f7822f1bfd09d63ed81b4840f49b4103804d02f103f607e81fe84cf439ca4e423980020984151901e811719b40454181808601b4201808e82bb060410f815c830308e41258181204108e6816823920a50576085826705f240720abc2d905ba129a097c12f02ad01760ea805c825f0574125812e82bb3f6c11c8fe880f7005c1a887a280bb023402e815d0356064c13a8037058617cc03d42a9879e01ec8aa415d879a017204fc0d30585017602e8271006e023413a81ab0186064c0858157043a027a0abcfeb1fee08bc7ee409f8186070c0858371013e0d6a085c10b2056407c12f90388217042c828823f2101) (ReplayFast.packedGroup 6 0x70c0f38131080a017a02bc05701563fa41118fec815709bc1308ff881130ea430e86e10107020c8488e2504c241ba036c06d02c607e40888049073a164c08d8e8b0112007c22181fb012b3d64024812102f902263c1858f013d01b60b1806c80f304646d74073a9f247a4067406f9d6a0142036cead015d015e6f18de104be3792029c057015500c600780af000a00c409a819d01aa08542ec8295246e1a8c352882f00661d8c2e080530da50196036816080af022411782a11fd9004e15e82bf069e3a6a004c1e703f20024009822b00e6054c0658095043601e40b4816327ee03b402b814300ca487c0d94065860e3c247ec8fe11f2e096c16684f300c9015e0a98fe506e2086c02b85e703be3eaa02bc60b23da171402b93f900dd01e600980950436079c03980cb03f2054c11580e106e2050c3788078812b079c30680738456004c0fc81e7015a0204039814b231a163c37a809080e7079c0d18013012a086c115800903ce01cc3788143017e411a04ac0ad02c6004c00481e7012a02cc0838451017a0684345846b0872398412f8e5c817b079c0d140b383ce0024009822b015a058c04a81a301ce068434586f10f9e3a9c8238191204d025604a810d263a0bac0064095820e025404c80d306fe002c03980cc812b068c10080890a6e10ac40594a7285a055404a40ad83ce059c0f381f9002608ac087809f0b1e4d449d140a1821a069c122853d1dfe0bba04fc109073902560f58f5481133f7c12f8fd880e71f441b8825f1fbd01be4468f5703d63f8a02bc19303b213ea01dc77903f2079c0618109073a18740cc81630c0a044201cc1f903ce04243cd814b02d20b4c15f8345010a104c611818f186204ac06c88c6802700ec0fc81e70026030c0b680388077079c0b681f90026030c01380cb00ae00ec18586f100f2050c12d851f0f51009e08780af004e2b3c04c869a807707e40f38013018605b406580f7007603fa02bc1f903ce004c061816d021e0c3400b81cb01ea03ea00bc1f903ce030c087860d015e01cc8aa85f3010a1f3c067401382da044408781f903ce02f405d8013061e0c340db8017089249b4421839d048602142c79351008e07140ed40478396048200bc01302da044405d80bd061e06dc25d830d021e00240f380170057072c04d40178c1a02bc067914d0f9e037c078401382da044405d80bd03f2079c00b814b257e004a00bc16d0222079c00b8f59005600e630681668057005c0f3816d02223d6401580cb0d2e03fa015c16d03ce059a00bc16d022202ec050810f03f2079c009926d01c600541a28017004e1a6c0ec82450209005e1a281f90166063a00ac1e702da04440fc884302d60594a588226802705b40f381110176043c0b281f9051e229c13f81a3015e005c01d400983f20e54009800908a2229c05d801502da059408780ef002f529c2234015872a004c0048451017603a40f381a3054608bc04f8de100560e543cb80ae801300e40f381f90026068c150822f072a007c00481a1015e05b4040816902c6021c3458fed027a3c642358371022a1a8410d81d303b207ac0ef8305012e3d747d88b7d293a173c74a40098072079c0fc801303460a8c11783950012044400a816b1b52011c00b830f01dd011e1ca8047294a118ca13807900660c2c25e8634802f00540b581e7045e004c0fc81a3007200241518395030e02b400b80ef0a7245da00ac03903ce08bc00981a300120a8c6f08015005707ac6dd40158072079c117801303f2068c02b80090d1611ac10d82a31bc20dc4088810f012a011c2ea816f1b62005445582c70056373a00ac1e7045e004c0fc81a3007200240878111012a011c2ea818b012500260b6816300123c2c0f581df1dee0614782400983ce05b410e816903f201bc2c9858f0b824fe404480eb03ce05b410e860d010e058c04081f91d6a039c177819925fe005411a8367068a189400481e901ba3aa2075cb6f11562f7c18186c11fe1022616293f70c1e0222037c1e702da0874306816303f2182c14e80930bca17ac34e81d900de022604482cb058e3eca044cc9b1f3101be4558bdf17c218ec5f2405783f2079c007816d02d2058c7f78edd1e3608741b8811503a60c0483988ab0b82024a01cc1e70026068c1178435086e003c04f8e668027079c0d180130222015c21781e7054608bc1ca8089006603ac6d48039047612f43e6877f00de05946d88115025a0a4414f81bf1b7501be6d4810f022210bc0b78de100de074c089849a81d7079c0098395011200cc151822f02d637841ca80af0b7e03ac11c86fb00f103ae1ca80fe8113004c0f38395015e015c08880bd03f247f407f401383ce07e40b6816902c6068c04482530c1a03cc150822f1fda0dc41ca813d002641bc8d186fb20d9004e150822f072a4804835868511aa004c25e8833012d022602b816903ce068c043816302da0a8411786430c7e191c10d92bf01123fb40f58f5c811307e40f380930a720a7406b80b10c4a050c83d405783ce08bc0fc809901d6073c16b8089026605b4040837f031e05841bf81dd00ad05861e68f6b0d3d04ce0f38099072a043c09980cb00e645540b080d28267079c1ca80f7813203fa075c1e701320a84151839501d6389c07ac0cb01fd03ae0f3809901d6068c079c2a1045e41c2075c1e70132)) (q (ReplayFast.packedGroup 6 0x41018bec802700041ae941f04063212006c1c9039600ba005c6c10d7e31e2000c0010046002a000c001052e1dcc062822b04c6004c188400b8002098c000800b001a004e32981e700ba007416482ad058100360008297018a08ac188400b80020a5c013800b0412096c50c81d50b32084409f821714f5002e009800d004e000414b822b0ad60cec01f854f03fe002c946885f109e1c84391929f0c3e04ec12d81d50422469c0e086511421004e0008297034a1b84115821100161944523400d8002079c0d28270800705c413140018026000c00681c3003200dc00081370d2e09946cd910500290066001827502e2084a009c21b00250056010807f0329004e0018013036a00ac009c013000600843b98019002a44140ae8025026e010c17883ad011e018c2e6806900d64e2c05181f30536288c1768b96804b441442292330bd6011200ac01900060034012801500421dcc0108043011e01ac03480911c7a18641a7864705e605540804015804a010c00a40258006003400c8137022e03e200cc0030042453491a818103fa052c71e81391d5a05d2009c003038609f40ec8013003200940b9829300d200ac1e682a88057000c00c8021001a034410080250632010413e82930386076403e82ab025e035c0118966804b0084967815b00ce088200cc001035220940bb40138006004c565804d2396005600180d10386003410387c50d2e4592009c02102f2010c18c400d8006003400980c900f9004e009803d04d249b400a8171021622fc0d54015802600f40108019011d004e0068001009204dc134926c801b003401094e70795003600691f329f21262006c0210379002e1838301145d000e006800b000602fc0254003801a002c0f381f90006004c3b98015011202ba00ac7730dc201ca009c003001a079c0e58013004a1a7a001c00d0016079c0fc813129f200540e5821b061e06e400180ab018e366c8d38032804f064c0ec81d50359005600587730dc2079ca7c8131001a09540f380508027003400581e703f2082c0258924801f1dcc0f381f90dc2400481a802306e20812006c1e70016058c0ea8599035e0882005c1e703f20024007816d02c605a4043821b002a030c00680650016064c0138129005a13ec75a81b9012600ac0094027846e01ec14c8283257e001410d81eb00271bc480089610285002e0f3800f001a01940fc8015018605b410d80090026002c0138eb5200600ae44c80b2804f014ca42809680270034007816d010e0024094800503d6400a006c1e703f20054061800f02da05a40b1800903b2009c08380130cb200ac06581491d6a00c4006808b04b207ac7ff8f0d12861ffa015c21b034600aa018c1491d6a00340f5900080571964029809706e22232009c00f004e00540f3809d03b207e4061816d0436021c04081690012002c15f80130346014c34d809700561c14161885b0c3a17b402c4013857e004c74d82850a4500ae01580528017058c0b6800903ce07e4a4e85390016485402982c306e2050c13d81d105dd009e00a81e7013a07ec0cd81d903f2030c007816d0436021c0b48163003e00240138031293a14e4005921500a61a6c16183710142050a018c2bf120a43b40dd87970c3a068c02982c300571bec04b402783f2002432c86251dca05ec7394015801e05b410d8087010205a40b1800903ce07e427f8171107e00540ec80270c320014015865901620cdc312808b06b62e045c18b7f0a9a02e488a402b810e05a40b1816d03ce07e415f879b040214dc21594a71015009e0b481e7010e02040b1816d03f2041c05a849b004e1774a5382290a6e12bc18e81cd028a08cc06b8090804f041c0b6800903f2196431284950a5a3ffa00ac00903ce07e412b82810a6207c424d8849294e1bc432c80b10c4a050c850400f83ce07e4007801503b207c4106401583ce068c088800f0176079c0fc802702a60e7430e80150105009e0f3800f015e0054037400f83ce07e406180270196003c0158032801f003c0f381f90186009c065805f03b2072c312400f83ce07e406180270196017c0f381f90186009c06580090396487c34b8135001e184c2da81e70196043c0048eb500a21bec0ac8165061601e40a1941b04b602940cb402b83ce07e40618027034600ac0ec805e8057079c0fc8538802b079c0d1800903f2030400a803320b238540a9826f03dd00560fc81e70346043c08880bb005620fc21780090df61894018814b02a6005402b40318cf202bc04d921f0d2e040c018402b808e00aa025c0a90dc201cc0258255014d01ce0f3821900e5012e05480c103ce07e40b881d5045606b437880510106052c93686970092003c1168147009603643d08a6b0d7a29ca060c1e703f202fc32c949d23ce4854060830f061614e404180af1086044407e40c183f202fca4e921503ce479c32c842f0cf2086c066883f0012044442180af02b2017c02885c1243e1a5c8f58031056a0adc4b18605018103360f380bf043607e4a4e921523ce1dcc3708539010502fe0f381f902e207640f881ac817b07541b2837f2706070a02dc05b14e5027e0e481c2812b044404f81a3012902ce826907d045e428a045c08b1d9101e603c8f13023e36ca03cc07904c20a8c78840ada83a459c187826681570d2c1bf837d064e4a9445b80370b7e) (q (ReplayFast.packedGroup 5 0x954001800500121dcc0f380070dc2005a002c1e7000a47a484881a30006060a002c1e703f2001c057814b024e0012003c16300060004005805d011a001c0b6860d034601c401c837100a5002e0ea85990006000413c8001001a07541108067031a1664001800b01ca02dc1d3864d0e9500360ea859904420634005800d000202641dd8003074e09e2006c1d5000600040f382768017002c0ea85988017002c02e808d001205b4000860d12c2000c0aa81410ce64232005c1d5035a08ac1248003005205c400180010386079c0e386f100c2003a001c00d0016000c0f381f90002094c127836502a205340b18255017a066c00f801900c219cc00886170756004a00cc1d526d614f408d84b10b261834008839d015d005e0398082801b002c00181e700020024006830f061a00dc00b860d021e49aca4892c70cc1004e09a801900a1003600680030012079c000860d00da004c92086f100361f3c06f885a803740040ef8fb8802705bc005947f272e10ea006c00302be094a005c36304a2003400d83630006079c000801302ae08ac378800b054e094c09187cf02c6020a009c22b0025006e001801583ce0052009c00303f2004c95e865880271bc400680a9257a004c37090a08027000c0fc800d0046469a006c00303f2000400482e1257a196437880850f9e0714850400b801a002c1c2400d80260e12001c00300ba000401184a7001a1de41a5826b0275003600186f100ba008c0ff8001001a11f433981d504a60d949b9815b1d0e05ec775400d80060174011803723de04ec000805d04d6129a001c003003a006c00693d51c7a094c127814d0042008c37881ff056100860848446803b000c54c81368037000c1868177026e450454c8054801b06a4001c00d0002000c306400d80420004306801b003a070c0e48035042607dc44a81e502120124027822d00190086000801b245d00762f380010c3a181a00dc5e90036167c0bb401b802a01dc00a84010002027c056825d0bd20c3c06d801b07a1003600680c71b35006637082e2802b000430640138392016c00181c914e60d1c2a9801314460c3c1a48d8921b228d41928075029e492c53540138002129c06f82890aa6062417d822b1469002e000800b0dc2004c511812525921bc41b1867308fa4352009c0130dc208ac51a86f105f6406a009c30f061a288c51a8241049229aa005c001001609240e1837f04e605b40d1860d012a02ba005c0010dc2002c6c48349061e436437880c5064a00840d181f90012047430682c280170724000800b0406104a005c0010026005418680c50042068c0fc803b0cb2002c3068096802b) (ReplayFast.packedGroup 0 0xa000c00081d504ed001600a81e702aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33495 : (runProg 6 (evenMask 217) (s33495,get4 s33495 0) p33495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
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
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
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
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h24 h60 h63 h64 h76 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s33495 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R Z7710 u104 104),(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),Z4809,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,Z5700,Z1847,Z1847⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6850,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R u76 Z172 76),Z4008,(R Z7797 u104 104),(R u76 Z172 76)⟩,⟨(R u29 Z1266 29),(R Z4892 u107 107),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2040,(R Z5828 u103 103),Z2040,Z2040⟩,⟨Z2846,Z7029,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z371 16),Z4442,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5511,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2243,Z6360,Z2243,Z2243⟩,⟨(R u60 Z3062 60),Z7318,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z4583,(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5601,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6668,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3422,(R Z7551 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3767,Z7735,(R u65 Z28 65)⟩,⟨Z1138,Z4829,Z1138,Z1138⟩,⟨(R u45 Z1873 45),(R Z5727 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2737,Z6869,Z2737,Z2737⟩⟩,⟨⟨Z247,Z4035,(R Z7815 u104 104),Z247⟩,⟨Z1329,Z5436,Z1329,Z1329⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨(R (R Z2892 u88 88) u104 104),Z7092,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z459,(R Z4491 u107 107),Z459,Z459⟩,⟨(R u93 Z1486 93),Z5530,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),Z6432,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7390,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4623 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,(R Z5625 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2515 113),Z6726,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3506,Z7585,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,Z7754,(R u65 Z64 65)⟩,⟨Z1174,Z4849,Z1174,Z1174⟩,⟨Z1948,Z5757,Z1948,Z1948⟩,⟨Z2773,Z6949,Z2773,Z2773⟩⟩,⟨⟨(R Z294 u78 78),Z4350,(R Z7839 u64 64),(R Z294 u78 78)⟩,⟨Z1358,Z5457,Z1358,Z1358⟩,⟨Z2158,Z6064,Z2158,Z2158⟩,⟨(R u60 Z2962 60),Z7221,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z528,(R Z4524 u103 103),Z528,Z528⟩,⟨(R u29 Z1507 29),(R Z5551 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2330 45),(R Z6540 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3304,Z7515,Z3304,Z3304⟩⟩,⟨⟨Z936,Z4655,Z936,Z936⟩,⟨Z1787,Z5654,Z1787,Z1787⟩,⟨(R u113 Z2550 113),Z6800,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3596,Z7615,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,Z7777,(R u1 Z102 1)⟩,⟨(R u24 Z1209 24),Z4869,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1989,(R Z5792 u103 103),Z1989,Z1989⟩,⟨(R u63 Z2801 63),Z6995,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4399 u107 107),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,(R Z5481 u103 103),Z1394,Z1394⟩,⟨Z2186,Z6164,Z2186,Z2186⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7266 u104 104),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4548,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1580 93),(R Z5573 u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2382,(R Z6604 u104 104),Z2382,Z2382⟩,⟨Z3327,Z7535,Z3327,Z3327⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z4702,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1825,(R Z5674 u107 107),Z1825,Z1825⟩,⟨(R u49 Z2590 49),Z6830,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3671,Z7693,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,Z7716,(R u1 Z12 1)⟩,⟨(R u93 Z1077 93),Z4815,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,(R Z5711 u107 107),Z1854,Z1854⟩,⟨(R Z2677 u84 84),Z6854,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z180,(R Z4018 u103 103),(R (R Z7802 u64 64) u104 104),Z180⟩,⟨(R u93 Z1292 93),Z5418,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2044,(R Z5839 u107 107),Z2044,Z2044⟩,⟨(R u24 Z2853 24),(R Z7036 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4450,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1440,(R Z5515 u107 107),Z1440,Z1440⟩,⟨(R u60 Z2248 60),Z6380,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3072 60),Z7343,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4595,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5606,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2491 49),Z6684,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3454,Z7555,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3811,(R Z7740 u64 64),(R u65 Z34 65)⟩,⟨(R Z1142 u88 88),Z4833,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1905 109),Z5733,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2749,Z6875,Z2749,Z2749⟩⟩,⟨⟨Z263,Z4043,Z7821,Z263⟩,⟨Z1341,Z5441,Z1341,Z1341⟩,⟨(R u45 Z2095 45),(R Z6000 u104 104),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2927 113),Z7142,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 Z477 14),Z4498,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1492 93),Z5535,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),(R Z6448 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3196,Z7492,Z3196,Z3196⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4628 u103 103) u107 107),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1759,(R Z5630 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2519 113),Z6755,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3550,Z7591,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,Z7761,(R u65 Z68 65)⟩,⟨(R Z1195 u88 88),(R Z4853 u107 107),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1969,(R Z5764 u103 103),Z1969,Z1969⟩,⟨Z2777,Z6953,Z2777,Z2777⟩⟩,⟨⟨(R Z298 u78 78),Z4356,Z7844,(R Z298 u78 78)⟩,⟨Z1369,Z5462,Z1369,Z1369⟩,⟨Z2162,Z6088,Z2162,Z2162⟩,⟨Z2979,(R Z7240 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R Z536 u12 12),(R Z4530 u107 107),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1527 93),Z5555,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),Z6556,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7519,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z979,Z4667,Z979,Z979⟩,⟨(R (R Z1812 u103 103) u107 107),Z5658,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u113 Z2554 113),(R Z6805 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3633,Z7621,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3946,Z7782,(R u65 Z116 65)⟩,⟨(R u24 (R u20 Z1213 20) 24),Z4874,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2001,Z5798,Z2001,Z2001⟩,⟨Z2817,Z7007,Z2817,Z2817⟩⟩,⟨⟨(R u24 Z356 24),Z4406,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1407,(R Z5486 u103 103),Z1407,Z1407⟩,⟨Z2197,(R Z6204 u104 104),Z2197,Z2197⟩,⟨(R u63 Z3016 63),Z7287,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4558 u103 103),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5582,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2393 45),(R Z6620 u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3337,(R Z7539 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u20 Z999 20),Z4715,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1829,(R (R Z5681 u103 103) u107 107),Z1829,Z1829⟩,⟨(R u113 Z2604 113),Z6837,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3680,(R Z7697 u104 104),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,Z7725,(R u65 Z20 65)⟩,⟨(R u24 Z1098 24),Z4819,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1864,(R Z5717 u103 103),Z1864,Z1864⟩,⟨Z2681,(R Z6858 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z195 1),Z4023,(R Z7806 u104 104),(R u1 Z195 1)⟩,⟨Z1307,Z5424,Z1307,Z1307⟩,⟨Z2048,Z5848,Z2048,Z2048⟩,⟨Z2867,Z7084,Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4462,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5521,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2256 60),Z6396,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7353,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4602,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5612,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6700 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3469,Z7564,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3820,(R Z7744 u104 104),(R u1 Z38 1)⟩,⟨Z1146,Z4839,Z1146,Z1146⟩,⟨Z1925,(R Z5739 u107 107),Z1925,Z1925⟩,⟨Z2756,Z6881,Z2756,Z2756⟩⟩,⟨⟨Z270,Z4322,Z7828,Z270⟩,⟨Z1348,(R Z5446 u103 103),Z1348,Z1348⟩,⟨(R Z2133 u107 107),Z6016,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u113 Z2939 113),(R Z7172 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4515,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5540,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2318 109),Z6508,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3207,Z7496,Z3207,Z3207⟩⟩,⟨⟨Z908,(R Z4634 u103 103),Z908,Z908⟩,⟨Z1763,Z5636,Z1763,Z1763⟩,⟨(R u49 Z2523 49),Z6770,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3570,Z7599,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z87,Z3875,(R Z7769 u104 104),Z87⟩,⟨(R Z1199 u88 88),Z4859,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1973 u104 104),Z5770,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2782,Z6983,Z2782,Z2782⟩⟩,⟨⟨(R Z322 u15 15),Z4374,(R Z7848 u64 64),(R Z322 u15 15)⟩,⟨Z1383,Z5468,Z1383,Z1383⟩,⟨Z2175,Z6120,Z2175,Z2175⟩,⟨(R Z2993 u124 124),(R Z7249 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4534,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u93 Z1533 93),(R Z5561 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6572 u104 104),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7523 u104 104),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4679 u107 107),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5664 u103 103),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u113 Z2558 113),(R Z6810 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3641,(R Z7629 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3994,(R Z7786 u64 64),(R u65 Z126 65)⟩,⟨(R u24 Z1217 24),(R Z4879 u103 103),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2032,Z5807,Z2032,Z2032⟩,⟨(R Z2836 u103 103),(R Z7012 u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u16 Z362 16),Z4415,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1411,Z5492,Z1411,Z1411⟩,⟨Z2204,(R Z6232 u64 64),Z2204,Z2204⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),Z7307,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4564,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R Z5590 u103 103),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2435,Z6636,Z2435,Z2435⟩,⟨Z3359,(R Z7543 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u20 Z1003 20),Z4801,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1833,(R Z5687 u107 107),Z1833,Z1833⟩,⟨(R u113 Z2614 113),Z6842,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3690,Z7702,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R Z7731 u64 64),(R u65 Z24 65)⟩,⟨Z1114,Z4824,Z1114,Z1114⟩,⟨Z1868,Z5721,Z1868,Z1868⟩,⟨(R u113 Z2713 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4030,(R Z7810 u104 104),(R u65 Z227 65)⟩,⟨Z1321,Z5432,Z1321,Z1321⟩,⟨Z2052,Z5864,Z2052,Z2052⟩,⟨(R Z2887 u104 104),Z7088,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4472,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),Z5525,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u76 Z2281 76),Z6416,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7364,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z797 16),Z4608,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1733,Z5618,Z1733,Z1733⟩,⟨(R u113 Z2511 113),Z6718,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,Z7579,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,Z7748,(R u1 Z44 1)⟩,⟨(R u24 Z1154 24),(R Z4843 u107 107),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1940,Z5748,Z1940,Z1940⟩,⟨Z2769,(R Z6909 u104 104),Z2769,Z2769⟩⟩,⟨⟨Z285,Z4336,Z7834,Z285⟩,⟨Z1354,Z5450,Z1354,Z1354⟩,⟨Z2151,Z6032,Z2151,Z2151⟩,⟨(R u60 Z2950 60),(R Z7207 u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u76 Z501 76),Z4520,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5545 u107 107),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2323 109),Z6524,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7500 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4643 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1772,Z5643,Z1772,Z1772⟩,⟨(R u49 Z2529 49),Z6796,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3578,(R Z7610 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R Z7773 u104 104),(R u1 Z92 1)⟩,⟨(R u24 Z1205 24),Z4863,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1978,Z5779,Z1978,Z1978⟩,⟨Z2786,Z6990,Z2786,Z2786⟩⟩,⟨⟨Z329,Z4384,Z329,Z329⟩,⟨Z1388,(R Z5475 u107 107),Z1388,Z1388⟩,⟨Z2182,(R Z6140 u104 104),Z2182,Z2182⟩,⟨(R Z2998 u124 124),Z7258,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4539,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5567,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2358 109),Z6588,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3319,(R Z7531 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u20 Z991 20),Z4694,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1821,Z5668,Z1821,Z1821⟩,⟨(R u49 Z2586 49),Z6815,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3647,Z7688,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,Z7792,(R u65 Z130 65)⟩,⟨(R u24 Z1221 24),Z4885,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2036,(R Z5821 u103 103),Z2036,Z2036⟩,⟨Z2840,Z7017,Z2840,Z2840⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z4430,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨(R u20 Z1415 20),Z5499,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2212,Z6272,Z2212,Z2212⟩,⟨(R u60 Z3055 60),(R Z7312 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4571,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R Z1654 u88 88),Z5594,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2467,(R Z6652 u64 64),Z2467,Z2467⟩,⟨Z3385,Z7547,Z3385,Z3385⟩⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R Z4805 u103 103),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1837,(R Z5693 u107 107),Z1837,Z1837⟩,⟨Z2626,Z6846,Z2626,Z2626⟩,⟨Z3710,(R Z7706 u104 104),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R (R Z7711 u64 64) u104 104),(R u1 Z4 1)⟩,⟨(R u29 Z1050 29),Z4811,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1848,Z5708,Z1848,Z1848⟩,⟨Z2660,Z6851,Z2660,Z2660⟩⟩,⟨⟨Z174,Z4012,(R Z7798 u104 104),Z174⟩,⟨(R u93 Z1281 93),Z4894,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,(R Z5830 u103 103),Z2041,Z2041⟩,⟨(R u24 Z2847 24),(R Z7030 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u24 Z372 24),Z4444,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u60 Z1426 60),Z5512,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2244,Z6364,Z2244,Z2244⟩,⟨(R u60 Z3066 60),Z7321,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4584,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1659,(R Z5602 u107 107),Z1659,Z1659⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6672 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3427,Z7552,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3769,Z7736,(R u65 Z29 65)⟩,⟨Z1139,(R Z4830 u103 103),Z1139,Z1139⟩,⟨(R u45 Z1880 45),(R Z5728 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2742,Z6871,Z2742,Z2742⟩⟩,⟨⟨(R u14 Z256 14),Z4036,(R (R Z7816 u64 64) u104 104),(R u14 Z256 14)⟩,⟨Z1330,(R Z5437 u107 107),Z1330,Z1330⟩,⟨(R u45 Z2084 45),Z5988,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2893,Z7093,Z2893,Z2893⟩⟩,⟨⟨(R u14 Z465 14),(R Z4492 u107 107),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1488 93),Z5532,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),Z6436,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7395,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4624 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1749,(R (R Z5626 u103 103) u107 107),Z1749,Z1749⟩,⟨(R u113 Z2516 113),Z6728,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3531,Z7586,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,Z7755,(R u65 Z65 65)⟩,⟨Z1186,Z4850,Z1186,Z1186⟩,⟨Z1957,Z5759,Z1957,Z1957⟩,⟨Z2774,Z6950,Z2774,Z2774⟩⟩,⟨⟨(R Z295 u78 78),Z4351,Z7840,(R Z295 u78 78)⟩,⟨Z1359,(R Z5458 u107 107),Z1359,Z1359⟩,⟨Z2159,(R Z6072 u104 104),Z2159,Z2159⟩,⟨Z2965,Z7224,Z2965,Z2965⟩⟩,⟨⟨Z532,Z4526,Z532,Z532⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5552,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2331 45),Z6544,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3305,Z7516,Z3305,Z3305⟩⟩,⟨⟨(R u20 Z941 20),Z4656,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1788,(R Z5655 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2551 113),Z6801,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3613,Z7616,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3884,Z7779,(R u1 Z103 1)⟩,⟨(R u24 Z1210 24),(R Z4870 u107 107),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1996,(R Z5794 u103 103),Z1996,Z1996⟩,⟨(R u63 Z2804 63),(R Z7001 u104 104),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4402,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1395,(R (R Z5482 u103 103) u107 107),Z1395,Z1395⟩,⟨Z2187,(R Z6168 u64 64),Z2187,Z2187⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7267 u104 104),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u76 Z600 76),Z4555,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1581 93),(R Z5575 u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),(R Z6608 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3328,Z7536,Z3328,Z3328⟩⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z4703,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1826,Z5676,Z1826,Z1826⟩,⟨(R u49 Z2591 49),(R Z6831 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3672,Z7694,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,Z7720,(R u1 Z15 1)⟩,⟨(R u93 Z1082 93),Z4816,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1858,Z5712,Z1858,Z1858⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6855 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4019 u103 103),(R Z7803 u104 104),(R u76 Z182 76)⟩,⟨(R u93 Z1293 93),Z5419,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2045,(R Z5841 u107 107),Z2045,Z2045⟩,⟨(R u24 Z2856 24),Z7039,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4451,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u76 Z1442 76),Z5516,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u60 Z2250 60),Z6384,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7344,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4596,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5608,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2495 49),(R Z6688 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3455,(R Z7556 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3813,(R Z7741 u104 104),Z35⟩,⟨(R Z1143 u88 88),Z4834,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1906 109),Z5734,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2750,Z6876,Z2750,Z2750⟩⟩,⟨⟨(R u14 Z264 14),Z4044,(R Z7822 u64 64),(R u14 Z264 14)⟩,⟨Z1342,Z5443,Z1342,Z1342⟩,⟨(R u109 Z2115 109),Z6004,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2928 113),Z7143,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4506,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1493 93),(R Z5536 u107 107),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z6496,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3198,(R Z7493 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4631 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1760,(R Z5632 u107 107),Z1760,Z1760⟩,⟨(R u113 Z2520 113),Z6758,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3563,Z7595,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R Z7762 u64 64),(R u65 Z69 65)⟩,⟨(R Z1196 u88 88),Z4854,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1970,(R Z5766 u103 103),Z1970,Z1970⟩,⟨Z2778,Z6956,Z2778,Z2778⟩⟩,⟨⟨(R Z299 u78 78),Z4362,(R Z7845 u64 64),(R Z299 u78 78)⟩,⟨Z1370,Z5464,Z1370,Z1370⟩,⟨Z2164,Z6092,Z2164,Z2164⟩,⟨Z2989,Z7242,Z2989,Z2989⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R Z4531 u107 107),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u93 Z1528 93),Z5557,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2335 45),Z6560,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7520,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z980,Z4668,Z980,Z980⟩,⟨(R (R Z1813 u103 103) u107 107),Z5659,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2555 113),Z6807,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3635,(R Z7622 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3954,Z7783,(R u65 Z117 65)⟩,⟨(R u24 (R u20 Z1214 20) 24),(R Z4876 u103 103),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2002,Z5800,Z2002,Z2002⟩,⟨Z2820,(R Z7009 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z357,Z4407,Z357,Z357⟩,⟨Z1408,(R Z5488 u107 107),Z1408,Z1408⟩,⟨Z2198,Z6212,Z2198,Z2198⟩,⟨(R u63 Z3018 63),Z7288,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4559 u103 103),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5587,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6624 u104 104),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3339,(R Z7540 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z4716,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1830,(R Z5682 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2605 113),Z6839,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3682,Z7698,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z7728,(R u65 Z21 65)⟩,⟨(R u24 Z1107 24),(R Z4820 u107 107),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1865 u104 104),Z5718,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2682 49),(R Z6859 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z218 u13 13),Z4024,(R (R Z7807 u64 64) u104 104),(R Z218 u13 13)⟩,⟨Z1310,(R Z5425 u107 107),Z1310,Z1310⟩,⟨Z2049,(R Z5853 u107 107),Z2049,Z2049⟩,⟨Z2868,Z7085,Z2868,Z2868⟩⟩,⟨⟨Z406,Z4464,Z406,Z406⟩,⟨(R u29 Z1468 29),Z5522,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2259 60),(R Z6400 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7354 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4603,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5613,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),Z6704,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3470,(R Z7565 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R Z7745 u104 104),(R u1 Z39 1)⟩,⟨(R Z1147 u88 88),Z4840,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1928,(R Z5741 u107 107),Z1928,Z1928⟩,⟨Z2757,(R Z6883 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z276,Z4326,Z7830,Z276⟩,⟨Z1349,Z5447,Z1349,Z1349⟩,⟨Z2136,Z6020,Z2136,Z2136⟩,⟨Z2942,Z7204,Z2942,Z2942⟩⟩,⟨⟨Z495,Z4516,Z495,Z495⟩,⟨Z1500,Z5542,Z1500,Z1500⟩,⟨(R u109 Z2319 109),Z6512,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3208,Z7497,Z3208,Z3208⟩⟩,⟨⟨Z926,(R Z4635 u103 103),Z926,Z926⟩,⟨Z1765,(R Z5638 u107 107),Z1765,Z1765⟩,⟨(R u49 Z2525 49),(R Z6771 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3572,Z7603,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3876,(R Z7770 u104 104),Z88⟩,⟨(R u24 (R u20 Z1202 20) 24),(R Z4860 u103 103),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R Z1974 u104 104),Z5772,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2783,(R Z6984 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z323,Z4378,Z7849,Z323⟩,⟨Z1384,Z5469,Z1384,Z1384⟩,⟨Z2176,Z6128,Z2176,Z2176⟩,⟨(R Z2994 u124 124),Z7251,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4535,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u93 Z1535 93),(R Z5562 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6576,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3316 u124 124),Z7524,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4686 u107 107),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1818,Z5665,Z1818,Z1818⟩,⟨Z2575,Z6811,Z2575,Z2575⟩,⟨Z3642,Z7630,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3996,Z7788,(R u65 Z127 65)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R Z4881 u103 103),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2033,Z5809,Z2033,Z2033⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7013 u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u24 Z363 24),Z4416,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1412,(R Z5494 u107 107),Z1412,Z1412⟩,⟨Z2209,Z6240,Z2209,Z2209⟩,⟨(R (R Z3049 u107 107) u124 124),Z7309,(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4566 u107 107),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1639,Z5591,Z1639,Z1639⟩,⟨(R u16 Z2444 16),Z6640,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3361,(R Z7544 u104 104),Z3361,Z3361⟩⟩,⟨⟨(R u20 Z1004 20),Z4802,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1834,Z5688,Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z6843,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3691,Z7703,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R Z7732 u64 64),(R u65 Z25 65)⟩,⟨Z1120,Z4826,Z1120,Z1120⟩,⟨(R Z1869 u104 104),Z5723,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2719 113),Z6863,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4031,(R (R Z7811 u64 64) u104 104),(R u65 Z232 65)⟩,⟨Z1322,Z5433,Z1322,Z1322⟩,⟨Z2053,Z5956,Z2053,Z2053⟩,⟨(R (R Z2889 u88 88) u104 104),Z7089,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4475,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5526 u107 107),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u76 Z2283 76),(R Z6420 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3158,Z7365,Z3158,Z3158⟩⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),Z4614,(R u16 (R (R Z802 u12 12) u15 15) 16),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨Z1734,(R Z5619 u107 107),Z1734,Z1734⟩,⟨(R u113 Z2512 113),(R Z6723 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,Z7581,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,Z7750,(R u1 Z45 1)⟩,⟨(R u24 Z1155 24),Z4844,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1943,(R Z5753 u103 103),Z1943,Z1943⟩,⟨Z2770,Z6915,Z2770,Z2770⟩⟩,⟨⟨Z286,(R Z4340 u103 103),Z7835,Z286⟩,⟨Z1355,Z5454,Z1355,Z1355⟩,⟨Z2152,Z6036,Z2152,Z2152⟩,⟨Z2956,Z7208,Z2956,Z2956⟩⟩,⟨⟨Z505,(R Z4521 u103 103),Z505,Z505⟩,⟨(R u29 Z1504 29),Z5546,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),Z6528,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7512,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4644 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1782,Z5645,Z1782,Z1782⟩,⟨(R u49 Z2530 49),Z6797,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3589,(R (R Z7611 u64 64) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R Z7774 u104 104),(R u1 Z99 1)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z4864,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1983,Z5781,Z1983,Z1983⟩,⟨Z2787,(R Z6991 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u79 Z331 79),(R Z4391 u103 103),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1389,Z5476,Z1389,Z1389⟩,⟨Z2183,Z6148,Z2183,Z2183⟩,⟨Z2999,Z7259,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z593 76),Z4540,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1564 29),Z5568,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z6592,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3320,Z7532,Z3320,Z3320⟩⟩,⟨⟨(R u20 Z992 20),Z4695,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1822,Z5670,Z1822,Z1822⟩,⟨(R u49 Z2587 49),Z6816,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3649,(R Z7689 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,Z4005,Z7794,Z141⟩,⟨(R u24 Z1225 24),Z4887,(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2037,(R (R Z5823 u103 103) u107 107),Z2037,Z2037⟩,⟨Z2841,Z7019,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z368 16),Z4432,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u60 Z1417 60),Z5501,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2214,Z6280,Z2214,Z2214⟩,⟨(R u60 Z3056 60),Z7313,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4572,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R Z1655 u80 80),Z5598,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2473,Z6656,Z2473,Z2473⟩,⟨Z3386,Z7548,Z3386,Z3386⟩⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z4806,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1838,(R Z5694 u107 107),Z1838,Z1838⟩,⟨Z2628,(R Z6847 u64 64),Z2628,Z2628⟩,⟨Z3715,(R Z7707 u104 104),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,Z7712,(R u1 Z5 1)⟩,⟨(R u93 Z1070 93),Z4813,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1852,(R Z5709 u103 103),Z1852,Z1852⟩,⟨(R Z2675 u124 124),Z6852,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u76 Z176 76),Z4015,(R Z7800 u104 104),(R u76 Z176 76)⟩,⟨(R u93 Z1286 93),Z4896,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2042,(R Z5833 u103 103),Z2042,Z2042⟩,⟨(R u24 Z2850 24),Z7031,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(R Z4446 u107 107),(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5513 u103 103),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u60 Z2245 60),Z6368,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3067 60),Z7323,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u79 Z767 79),(R Z4591 u103 103),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5603,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6676,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3451,Z7553,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,Z7738,(R u65 Z30 65)⟩,⟨Z1140,Z4831,Z1140,Z1140⟩,⟨(R u45 Z1885 45),(R Z5730 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2746,Z6872,Z2746,Z2746⟩⟩,⟨⟨(R u14 Z261 14),Z4041,(R (R Z7817 u64 64) u104 104),(R u14 Z261 14)⟩,⟨Z1333,Z5438,Z1333,Z1333⟩,⟨(R u45 Z2089 45),Z5992,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u49 Z2895 49),(R Z7106 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z466 14),Z4495,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1489 93),Z5533,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),Z6440,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3183 u61 61),Z7490,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4626 u103 103) u107 107),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,(R Z5627 u103 103),Z1751,Z1751⟩,⟨(R u113 Z2517 113),Z6729,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3540,(R Z7589 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,Z7756,(R u65 Z66 65)⟩,⟨Z1192,(R Z4851 u103 103),Z1192,Z1192⟩,⟨Z1960,(R (R Z5762 u103 103) u107 107),Z1960,Z1960⟩,⟨Z2775,(R Z6951 u104 104),Z2775,Z2775⟩⟩,⟨⟨Z296,Z4352,(R Z7841 u64 64),Z296⟩,⟨Z1360,Z5459,Z1360,Z1360⟩,⟨Z2160,Z6076,Z2160,Z2160⟩,⟨Z2966,Z7238,Z2966,Z2966⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4527,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u29 Z1509 29),(R Z5553 u107 107),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2332 45),Z6548,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3306,Z7517,Z3306,Z3306⟩⟩,⟨⟨(R u20 Z945 20),Z4659,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1789,Z5656,Z1789,Z1789⟩,⟨(R u113 Z2552 113),Z6803,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3620,Z7618,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,Z7780,(R u1 Z104 1)⟩,⟨(R u24 Z1211 24),Z4871,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z1998,(R Z5796 u107 107),Z1998,Z1998⟩,⟨(R u63 Z2807 63),Z7002,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z349 u103 103),Z4403,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1401,(R Z5483 u103 103),Z1401,Z1401⟩,⟨Z2188,Z6184,Z2188,Z2188⟩,⟨(R u60 Z3007 60),(R Z7269 u104 104),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u76 Z601 76),Z4556,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5577,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2384 45),(R Z6612 u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3333,Z7537,Z3333,Z3333⟩⟩,⟨⟨(R u20 Z997 20),Z4704,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1827,Z5678,Z1827,Z1827⟩,⟨(R u113 Z2602 113),Z6833,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3675,Z7695,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,Z7721,(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),Z4817,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1859,Z5713,Z1859,Z1859⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6856 u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4020 u103 103),(R Z7804 u104 104),(R u76 Z185 76)⟩,⟨(R u93 Z1299 93),Z5420,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2046,Z5843,Z2046,Z2046⟩,⟨(R u24 Z2859 24),Z7054,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4452,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u76 Z1445 76),Z5517,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2253,Z6388,Z2253,Z2253⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7345 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R Z4599 u107 107),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5609 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),Z6692,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3456,Z7559,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R Z7742 u104 104),(R u1 Z36 1)⟩,⟨(R Z1144 u88 88),Z4836,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1920 u103 103),Z5736,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2752,(R Z6877 u64 64),Z2752,Z2752⟩⟩,⟨⟨(R u14 Z265 14),Z4314,Z7823,(R u14 Z265 14)⟩,⟨Z1343,Z5444,Z1343,Z1343⟩,⟨(R u109 Z2116 109),Z6008,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),Z7165,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4507,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1495 93),Z5537,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z6500,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3205,Z7494,Z3205,Z3205⟩⟩,⟨⟨Z883,(R Z4632 u103 103),Z883,Z883⟩,⟨Z1761,Z5633,Z1761,Z1761⟩,⟨(R u113 Z2521 113),Z6759,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3564,(R Z7597 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R Z7767 u64 64),(R u65 Z70 65)⟩,⟨(R Z1197 u88 88),Z4855,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1971 u104 104),(R Z5768 u107 107),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2780,(R Z6963 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z300,Z4364,Z7846,Z300⟩,⟨Z1380,Z5466,Z1380,Z1380⟩,⟨Z2166,Z6096,Z2166,Z2166⟩,⟨Z2990,(R Z7247 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4532 u107 107),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u93 Z1530 93),(R Z5559 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6564,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7521 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4675 u107 107),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1814 u103 103),Z5661,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),Z6808,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3637,Z7625,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3990,Z7784,(R u65 Z118 65)⟩,⟨(R u24 Z1215 24),(R (R Z4877 u103 103) u107 107),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2003,(R Z5803 u107 107),Z2003,Z2003⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7010 u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u16 Z358 16),Z4408,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1409,Z5489,Z1409,Z1409⟩,⟨Z2199,Z6216,Z2199,Z2199⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z7290,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4560 u103 103),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1606,Z5588,Z1606,Z1606⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z6628 u64 64) u104 104),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3351,(R Z7541 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z4799,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1831,(R Z5683 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2612 113),(R Z6840 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3684,Z7699,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R Z7729 u64 64),(R u65 Z22 65)⟩,⟨(R u24 Z1108 24),Z4821,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1866 u104 104),(R Z5719 u107 107),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2688 49),(R Z6860 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4027 u107 107),(R Z7808 u104 104),(R u65 Z221 65)⟩,⟨Z1315,Z5426,Z1315,Z1315⟩,⟨Z2050,(R Z5855 u107 107),Z2050,Z2050⟩,⟨Z2871,Z7086,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z408 1),Z4470,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1473 29),Z5523,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2264 u12 12),Z6408,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7360,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4604,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1712,Z5615,Z1712,Z1712⟩,⟨(R u113 Z2509 113),(R Z6708 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3471,(R Z7566 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R Z7746 u104 104),(R u1 Z40 1)⟩,⟨Z1148,(R Z4841 u103 103),Z1148,Z1148⟩,⟨Z1936,Z5743,Z1936,Z1936⟩,⟨Z2762,Z6887,Z2762,Z2762⟩⟩,⟨⟨Z277,Z4330,(R Z7831 u64 64),Z277⟩,⟨Z1351,(R Z5448 u107 107),Z1351,Z1351⟩,⟨Z2138,Z6024,Z2138,Z2138⟩,⟨Z2946,Z7205,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z499 76),Z4518,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1501 29),(R Z5543 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),Z6516,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3209,Z7498,Z3209,Z3209⟩⟩,⟨⟨Z927,(R Z4636 u103 103),Z927,Z927⟩,⟨Z1770,(R Z5639 u107 107),Z1770,Z1770⟩,⟨(R u49 Z2527 49),Z6793,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3574,(R Z7605 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R Z7771 u104 104),(R u1 Z90 1)⟩,⟨(R u24 Z1203 24),Z4861,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1975,(R Z5774 u107 107),Z1975,Z1975⟩,⟨Z2784,Z6985,Z2784,Z2784⟩⟩,⟨⟨(R Z325 u15 15),Z4379,(R Z7851 u64 64),(R Z325 u15 15)⟩,⟨Z1385,(R Z5473 u103 103),Z1385,Z1385⟩,⟨Z2177,Z6132,Z2177,Z2177⟩,⟨(R Z2995 u124 124),Z7255,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z546 76),Z4536,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1554 29),(R Z5564 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z6580,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3317,Z7525,Z3317,Z3317⟩⟩,⟨⟨Z988,(R Z4687 u107 107),Z988,Z988⟩,⟨Z1819,(R Z5666 u107 107),Z1819,Z1819⟩,⟨(R u49 Z2578 49),Z6812,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3644,(R Z7631 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,Z7789,(R u65 Z128 65)⟩,⟨(R u24 (R u20 Z1219 20) 24),(R Z4883 u107 107),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2034,(R (R Z5817 u103 103) u107 107),Z2034,Z2034⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7014 u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4422,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1413,(R Z5495 u107 107),Z1413,Z1413⟩,⟨Z2210,Z6256,Z2210,Z2210⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),Z7310,(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4567 u107 107),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1645,(R Z5592 u107 107),Z1645,Z1645⟩,⟨(R u16 Z2453 16),Z6644,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3373,(R (R Z7545 u64 64) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u20 Z1005 20),Z4803,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1835,Z5689,Z1835,Z1835⟩,⟨(R u113 Z2616 113),Z6844,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3707,(R Z7704 u64 64),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R Z7733 u104 104),(R u65 Z26 65)⟩,⟨Z1128,Z4827,Z1128,Z1128⟩,⟨(R Z1870 u104 104),(R Z5725 u103 103),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2731,Z6864,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z233 65),Z4032,(R Z7813 u104 104),(R u65 Z233 65)⟩,⟨Z1323,Z5434,Z1323,Z1323⟩,⟨Z2055,Z5960,Z2055,Z2055⟩,⟨(R (R Z2890 u88 88) u104 104),Z7090,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4483 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1484 93),Z5527,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u76 Z2286 76),Z6424,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7377,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4615,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z5621,Z1735,Z1735⟩,⟨(R u113 Z2513 113),Z6724,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3503,Z7582,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,Z7751,(R u65 Z62 65)⟩,⟨(R u24 Z1158 24),Z4845,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1945,Z5754,Z1945,Z1945⟩,⟨Z2771,Z6918,Z2771,Z2771⟩⟩,⟨⟨Z289,(R Z4346 u107 107),(R Z7836 u64 64),Z289⟩,⟨Z1356,Z5455,Z1356,Z1356⟩,⟨Z2156,Z6052,Z2156,Z2156⟩,⟨(R u60 Z2958 60),Z7209,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4522 u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1505 29),Z5547,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6532 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7513,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4651 u107 107),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1783,Z5648,Z1783,Z1783⟩,⟨(R u49 Z2532 49),(R Z6798 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3591,Z7612,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R (R Z7775 u64 64) u104 104),(R u1 Z100 1)⟩,⟨(R u24 (R u20 Z1207 20) 24),Z4866,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z1984,(R Z5789 u103 103),Z1984,Z1984⟩,⟨(R u63 Z2795 63),Z6992,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z332,(R Z4392 u103 103),Z332,Z332⟩,⟨Z1391,Z5477,Z1391,Z1391⟩,⟨Z2184,Z6156,Z2184,Z2184⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7260,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4546,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5570,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2361 109),Z6596,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3323,Z7533,Z3323,Z3323⟩⟩,⟨⟨(R u20 Z993 20),Z4696,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1823,(R Z5672 u103 103),Z1823,Z1823⟩,⟨(R u49 Z2588 49),(R Z6817 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3651,Z7690,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4006,(R Z7795 u64 64),(R u20 Z160 20)⟩,⟨Z1254,(R Z4889 u107 107),Z1254,Z1254⟩,⟨Z2038,(R (R Z5824 u103 103) u107 107),Z2038,Z2038⟩,⟨Z2843,Z7020,Z2843,Z2843⟩⟩,⟨⟨(R u24 Z369 24),Z4434,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u20 Z1418 20),Z5509,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2215,(R Z6292 u64 64),Z2215,Z2215⟩,⟨(R u60 Z3060 60),Z7314,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z4575,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5599,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6660,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3413,Z7549,Z3413,Z3413⟩⟩,⟨⟨(R u20 Z1009 20),(R Z4807 u107 107),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1843,(R Z5696 u107 107),Z1843,Z1843⟩,⟨(R u60 Z2645 60),(R Z6848 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3716,(R Z7708 u104 104),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,Z7715,(R u1 Z8 1)⟩,⟨(R u93 Z1076 93),Z4814,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1853,Z5710,Z1853,Z1853⟩,⟨(R (R Z2676 u84 84) u124 124),Z6853,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u76 Z178 76),Z4016,(R Z7801 u104 104),(R u76 Z178 76)⟩,⟨(R u93 Z1287 93),Z4899,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2043,(R Z5838 u107 107),Z2043,Z2043⟩,⟨Z2852,Z7032,Z2852,Z2852⟩⟩,⟨⟨Z380,(R Z4448 u107 107),Z380,Z380⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5514,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2247,Z6376,Z2247,Z2247⟩,⟨(R u60 Z3068 60),Z7326,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u79 Z768 79),(R Z4592 u103 103),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5604,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6680,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3452,Z7554,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,Z7739,(R u65 Z32 65)⟩,⟨Z1141,(R Z4832 u107 107),Z1141,Z1141⟩,⟨(R u45 Z1886 45),(R Z5732 u107 107),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2748,(R Z6873 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u14 Z262 14),Z4042,Z7820,(R u14 Z262 14)⟩,⟨Z1337,Z5439,Z1337,Z1337⟩,⟨(R u45 Z2090 45),Z5996,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2921 113),Z7135,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z476 14),Z4496,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1490 93),(R Z5534 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6444,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3195,Z7491,Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4627 u103 103) u107 107),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,(R Z5628 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2518 113),Z6746,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3547,Z7590,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,Z7757,(R u65 Z67 65)⟩,⟨Z1193,Z4852,Z1193,Z1193⟩,⟨Z1968,(R Z5763 u103 103),Z1968,Z1968⟩,⟨Z2776,Z6952,Z2776,Z2776⟩⟩,⟨⟨(R Z297 u78 78),Z4354,(R Z7842 u64 64),(R Z297 u78 78)⟩,⟨Z1368,Z5460,Z1368,Z1368⟩,⟨Z2161,Z6080,Z2161,Z2161⟩,⟨Z2978,Z7239,Z2978,Z2978⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4528,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5554,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6552,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3310,Z7518,Z3310,Z3310⟩⟩,⟨⟨Z962,Z4666,Z962,Z962⟩,⟨Z1791,(R Z5657 u107 107),Z1791,Z1791⟩,⟨(R u113 Z2553 113),Z6804,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3632,Z7620,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R Z7781 u64 64),(R u65 Z115 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z4872,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z1999,Z5797,Z1999,Z1999⟩,⟨Z2810,Z7004,Z2810,Z2810⟩⟩,⟨⟨Z353,Z4404,Z353,Z353⟩,⟨Z1406,(R Z5484 u103 103),Z1406,Z1406⟩,⟨Z2191,Z6196,Z2191,Z2191⟩,⟨(R u60 Z3009 60),Z7285,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4557 u103 103),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1590 93),Z5579,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6616 u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3335,(R Z7538 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u20 Z998 20),Z4714,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1828,(R Z5680 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2603 113),Z6834,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3677,(R Z7696 u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R Z7722 u64 64),(R u65 Z19 65)⟩,⟨Z1095,(R Z4818 u103 103),Z1095,Z1095⟩,⟨Z1860,Z5715,Z1860,Z1860⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6857 u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z190 u84 84),Z4022,(R Z7805 u104 104),(R Z190 u84 84)⟩,⟨Z1304,(R Z5423 u103 103),Z1304,Z1304⟩,⟨Z2047,Z5845,Z2047,Z2047⟩,⟨(R Z2861 u64 64),Z7082,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4454,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u76 Z1451 76),Z5519,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u60 Z2254 60),Z6392,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7347,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R Z4600 u107 107),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5610,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),Z6696,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3458,Z7562,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R Z7743 u104 104),(R u1 Z37 1)⟩,⟨(R Z1145 u88 88),Z4838,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1924,(R Z5738 u107 107),Z1924,Z1924⟩,⟨Z2754,Z6879,Z2754,Z2754⟩⟩,⟨⟨(R u14 Z267 14),Z4318,Z7825,(R u14 Z267 14)⟩,⟨Z1347,Z5445,Z1347,Z1347⟩,⟨(R u109 Z2128 109),Z6012,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),(R Z7169 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z488 76),Z4514,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1497 93),Z5538,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),(R Z6504 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3206,Z7495,Z3206,Z3206⟩⟩,⟨⟨(R u20 Z894 20),(R Z4633 u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1762,Z5634,Z1762,Z1762⟩,⟨Z2522,Z6769,Z2522,Z2522⟩,⟨Z3566,Z7598,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R Z7768 u64 64),(R u65 Z71 65)⟩,⟨(R Z1198 u88 88),Z4857,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1972 u104 104),Z5769,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2781,Z6965,Z2781,Z2781⟩⟩,⟨⟨(R Z321 u15 15),Z4370,(R Z7847 u64 64),(R Z321 u15 15)⟩,⟨Z1382,(R Z5467 u107 107),Z1382,Z1382⟩,⟨Z2170,(R Z6100 u64 64),Z2170,Z2170⟩,⟨Z2991,Z7248,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z541 76),Z4533,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1531 93),(R (R Z5560 u103 103) u107 107),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),(R Z6568 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3314 u127 127),Z7522,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4676 u107 107),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1815 u107 107),Z5663,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u113 Z2557 113),Z6809,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3639,Z7628,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3992,Z7785,(R u65 Z125 65)⟩,⟨(R u24 Z1216 24),(R Z4878 u103 103),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2031,(R Z5805 u107 107),Z2031,Z2031⟩,⟨(R Z2835 u127 127),(R Z7011 u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z4414,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1410,Z5490,Z1410,Z1410⟩,⟨Z2203,Z6220,Z2203,Z2203⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7292 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4563,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u24 (R u16 Z1614 16) 24),Z5589,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6632,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3352,(R Z7542 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z4800,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1832,(R Z5685 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2613 113),Z6841,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3689,Z7700,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,Z7730,(R u65 Z23 65)⟩,⟨(R u24 Z1111 24),Z4822,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1867 u104 104),Z5720,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2708 113),(R Z6861 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4028 u107 107),(R Z7809 u104 104),(R u65 Z226 65)⟩,⟨Z1317,Z5427,Z1317,Z1317⟩,⟨Z2051,(R Z5858 u107 107),Z2051,Z2051⟩,⟨Z2877,(R Z7087 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z434 65),Z4471,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1474 29),(R Z5524 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2279,Z6412,Z2279,Z2279⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7362 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4607,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1723,(R Z5617 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2510 113),(R Z6712 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3472,Z7578,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R (R Z7747 u64 64) u104 104),(R u1 Z42 1)⟩,⟨(R u24 Z1149 24),Z4842,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1937,Z5745,Z1937,Z1937⟩,⟨Z2764,(R Z6893 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z283,Z4332,(R Z7832 u64 64),Z283⟩,⟨Z1353,Z5449,Z1353,Z1353⟩,⟨Z2150,(R Z6028 u64 64),Z2150,Z2150⟩,⟨(R u60 Z2947 60),Z7206,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u76 Z500 76),Z4519,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1502 29),Z5544,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z6520,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7499,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4642 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1771,(R Z5641 u107 107),Z1771,Z1771⟩,⟨(R u49 Z2528 49),Z6795,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3575,(R Z7606 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R Z7772 u104 104),(R u1 Z91 1)⟩,⟨(R u24 Z1204 24),(R Z4862 u107 107),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z1976 u104 104),(R Z5775 u107 107),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2785,Z6986,Z2785,Z2785⟩⟩,⟨⟨(R u79 Z328 79),Z4380,(R Z7852 u64 64),(R u79 Z328 79)⟩,⟨Z1386,Z5474,Z1386,Z1386⟩,⟨Z2181,Z6136,Z2181,Z2181⟩,⟨(R Z2996 u124 124),(R Z7257 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4538,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1555 29),(R Z5566 u107 107),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6584,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3318,Z7528,Z3318,Z3318⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z4688 u107 107),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1820,Z5667,Z1820,Z1820⟩,⟨(R u49 Z2579 49),Z6813,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3645,(R Z7632 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4000,(R Z7790 u64 64),(R u65 Z129 65)⟩,⟨(R u24 (R u20 Z1220 20) 24),Z4884,(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨Z2035,(R Z5819 u103 103),Z2035,Z2035⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7015 u64 64) u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z366,Z4426,Z366,Z366⟩,⟨Z1414,(R Z5497 u107 107),Z1414,Z1414⟩,⟨Z2211,Z6260,Z2211,Z2211⟩,⟨(R u60 Z3054 60),Z7311,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4568 u107 107),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5593,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2456 u64 64),Z6648,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3382,Z7546,Z3382,Z3382⟩⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),Z4804,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1836,Z5691,Z1836,Z1836⟩,⟨(R u113 Z2617 113),Z6845,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3708,(R Z7705 u104 104),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,Z7734,(R u65 Z27 65)⟩,⟨Z1131,Z4828,Z1131,Z1131⟩,⟨Z1871,(R (R Z5726 u103 103) u107 107),Z1871,Z1871⟩,⟨Z2734,(R Z6868 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z244 u77 77),Z4034,(R (R Z7814 u64 64) u104 104),(R Z244 u77 77)⟩,⟨Z1327,(R Z5435 u103 103),Z1327,Z1327⟩,⟨Z2056,Z5976,Z2056,Z2056⟩,⟨(R (R Z2891 u88 88) u104 104),Z7091,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4490 u107 107),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1485 93),Z5528,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2289 u107 107) u124 124),Z6428,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7386,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4616,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z5623,Z1736,Z1736⟩,⟨(R u113 Z2514 113),Z6725,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3505,Z7583,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,Z7752,(R u65 Z63 65)⟩,⟨Z1161,Z4847,Z1161,Z1161⟩,⟨Z1946,Z5756,Z1946,Z1946⟩,⟨Z2772,(R Z6924 u104 104),Z2772,Z2772⟩⟩,⟨⟨Z292,(R Z4347 u107 107),Z7838,Z292⟩,⟨Z1357,(R Z5456 u103 103),Z1357,Z1357⟩,⟨Z2157,Z6060,Z2157,Z2157⟩,⟨(R u60 Z2959 60),Z7212,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z512,(R Z4523 u103 103),Z512,Z512⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5549,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2329,Z6536,Z2329,Z2329⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7514 u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z934,(R Z4652 u107 107),Z934,Z934⟩,⟨Z1786,Z5653,Z1786,Z1786⟩,⟨(R u113 Z2549 113),Z6799,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3595,Z7613,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,Z7776,(R u1 Z101 1)⟩,⟨(R u24 (R u20 Z1208 20) 24),(R Z4868 u103 103),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z1987,(R (R Z5790 u103 103) u107 107),Z1987,Z1987⟩,⟨(R u63 Z2796 63),(R Z6993 u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4395,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1393,Z5479,Z1393,Z1393⟩,⟨Z2185,Z6160,Z2185,Z2185⟩,⟨(R u60 Z3002 60),Z7262,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u76 Z595 76),Z4547,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5572 u107 107),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2363 109),(R Z6600 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3325,Z7534,Z3325,Z3325⟩⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z4701,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1824,Z5673,Z1824,Z1824⟩,⟨(R u49 Z2589 49),Z6829,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3658,Z7691,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4007,(R Z7796 u64 64),(R Z163 u12 12)⟩,⟨(R u29 Z1255 29),(R Z4890 u107 107),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2039,(R (R Z5826 u103 103) u107 107),Z2039,Z2039⟩,⟨(R u24 Z2844 24),Z7028,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R Z4440 u103 103),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R u60 Z1420 60),Z5510,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2242,Z6352,Z2242,Z2242⟩,⟨(R u60 Z3061 60),Z7317,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4576,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5600 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),Z6664,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3417,Z7550,Z3417,Z3417⟩⟩,⟨⟨Z1042,Z4808,Z1042,Z1042⟩,⟨Z1846,Z5698,Z1846,Z1846⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6849,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,⟨Z3718,(R Z7709 u104 104),Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33495 ok33495)
