import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s36134 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 9076536757075279380502) (lf 57349)) (node (lf 1026919682631049378) (lf 1008922871206674499) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1728707) (lf 9371900848231422787630) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1130511269750145062) (lf 7852564549) (lf 7852564549))) (node (node (lf 13356032135) (lf 878300893584719896) (lf 17181573200) (lf 13356032135)) (node (lf 846771849111306380) (lf 8265042148516679974936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 630859) (lf 9371909869724328706120) (lf 630859) (lf 630859)) (node (lf 909359) (lf 1107994370387132486) (lf 909359) (lf 909359))) (node (node (lf 10134659219) (lf 107214463729704) (lf 140748629147686) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 8265105201110486532124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 1044920335097200652) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249001705) (lf 114358336749576) (lf 17249001705) (lf 17249001705))) (node (node (lf 1253401) (lf 963869282075697204) (lf 1044949469739286608) (lf 1253401)) (node (lf 1564851) (lf 8264925065921484406828) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 1130504671606538262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326231) (lf 1153051256375050252) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597575) (lf 3408225) (lf 108862657576996) (lf 1597575)) (node (lf 1035927981531652258) (lf 6715317487938654404632) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630279) (lf 7896107282434980642868) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1130538757541249062) (lf 7986815079) (lf 7986815079))) (node (node (lf 13490135177) (lf 963853888912908312) (lf 135255903092846) (lf 13490135177)) (node (lf 131403384938639) (lf 85767007567900) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 1130485978969063432) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315726417) (lf 127553751547992) (lf 7315726417) (lf 7315726417))) (node (node (lf 46732801187861) (lf 123158389325864) (lf 1153035866164822072) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 900815587817930792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 47834326425623) (lf 1130494775464869902) (lf 47834326425623) (lf 47834326425623)) (node (lf 208914994790460) (lf 6789149491433807593480) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 828746454143238280) (lf 954863182198366262) (lf 1099008059235991640) (lf 828746454143238280)) (node (lf 4094074925) (lf 7379562415175108132908) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 11007123492) (lf 15101321431) (lf 15101321431)) (node (lf 3227941) (lf 8560181040999756775438) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3195253) (lf 17181229094) (lf 4630683653)) (node (lf 7046766629) (lf 6715389545532692463640) (lf 7046766629) (lf 7046766629)) (node (lf 40136939708425) (lf 900819986133090358) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1130538758749208632) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797121270128132100) (lf 878300893853155356) (lf 1153022670682914852) (lf 9887797121270128132100)) (node (lf 532521) (lf 6715398554930970476572) (lf 532521) (lf 532521)) (node (lf 5436448841) (lf 137997836812296) (lf 5436448841) (lf 5436448841)) (node (lf 7852433461) (lf 1130538761970434152) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136348821) (lf 954857684640038947) (lf 8560226106682844512324) (lf 117110136348821)) (node (lf 35737953558581) (lf 100060658843688) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 1107970730014720014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067233) (lf 7674728314962298044424) (lf 17249067233) (lf 17249067233))) (node (node (lf 103914386137229) (lf 954868685058244672) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 9371900847131911159852) (lf 532543) (lf 532543)) (node (lf 140752589652176) (lf 15838961772) (lf 140752589652176) (lf 140752589652176)) (node (lf 3277113) (lf 108861583835156) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 130855037943876) (lf 4764803079)) (node (lf 11745452171) (lf 810731500911099928) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 954868679756578880) (lf 57730333745161) (lf 57730333745161)) (node (lf 893035) (lf 1130537660042870852) (lf 893035) (lf 893035))) (node (node (lf 11745222795) (lf 963877533110681628) (lf 1153055656032239652) (lf 11745222795)) (node (lf 93091568025198314593337380) (lf 7379562406379015110684) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 698140415009931276) (lf 14295916691) (lf 14295916691)) (node (lf 16577880247) (lf 6051171642093026263048) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838659591) (lf 1008901980485607470) (lf 936857580050448454) (lf 5838659591)) (node (lf 12953526455) (lf 117653516156968) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 1130517865612050452) (lf 680011) (lf 680011)) (node (lf 3482023) (lf 1071931485487562760) (lf 3482023) (lf 3482023))) (node (node (lf 417827) (lf 1008916274136809539) (lf 417827) (lf 417827)) (node (lf 4362592313) (lf 9371765740242601426990) (lf 4362592313) (lf 4362592313)) (node (lf 1892547) (lf 1130512369127571492) (lf 1892547) (lf 1892547)) (node (lf 3162439) (lf 9003074038853966594068) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548875) (lf 3211609) (lf 8560117995003019984918) (lf 548875)) (node (lf 1368103) (lf 1144030866671910996) (lf 1368103) (lf 1368103)) (node (lf 46734412128261) (lf 7084369478396991160372) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 1130517866820010022) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740061028098481635332) (lf 864780748853870616) (lf 16375513176) (lf 9740061028098481635332)) (node (lf 8707709974640019669132) (lf 1008889885857775640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128656485138570) (lf 1144030862041055308) (lf 128656485138570) (lf 128656485138570)) (node (lf 140203773452463) (lf 114359611883600) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 105564055535656) (lf 1153055656166457382) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 810742494416699432) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364932) (lf 1071941932861472780) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248985273) (lf 130851011411976) (lf 17248985273) (lf 17248985273))) (node (node (lf 31337759301641) (lf 1008905279020490804) (lf 140751447720016) (lf 31337759301641)) (node (lf 1466539) (lf 7379508371979579588652) (lf 1466539) (lf 1466539)) (node (lf 794717) (lf 1130517865746268182) (lf 794717) (lf 794717)) (node (lf 3440925) (lf 108861181181966) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3162467) (lf 129753378816036) (lf 1335443)) (node (lf 2751782949) (lf 7895909108658213191704) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 963869282075770932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 891813891691561016) (lf 7449927751) (lf 7449927751))) (node (node (lf 2885787659) (lf 1144003925751349272) (lf 17181884534) (lf 2885787659)) (node (lf 1071952929991475342) (lf 1144000075715117084) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436432455) (lf 1130493675550572552) (lf 5436432455) (lf 5436432455)) (node (lf 1657385143260479568) (lf 138004682096728) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 117108257235091) (lf 783720904101576748) (lf 8707908139066776682552) (lf 117108257235091)) (node (lf 101717107859607) (lf 1008901980485435432) (lf 101717107859607) (lf 101717107859607)) (node (lf 12617969311018801217558) (lf 1130511268139532302) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2089087) (lf 747672310840082440) (lf 2089087) (lf 2089087))) (node (node (lf 101165338640520) (lf 1008906378532118582) (lf 1153051262549065832) (lf 101165338640520)) (node (lf 499757) (lf 8265006130714777223212) (lf 499757) (lf 499757)) (node (lf 1585320401323098192) (lf 12349300792) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162407) (lf 1062927584633487374) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3277175) (lf 12348751928) (lf 11074084997)) (node (lf 3825541129) (lf 7895981166252251250712) (lf 3825541129) (lf 3825541129)) (node (lf 57730333745223) (lf 954863182198439990) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047028777) (lf 1130512371275055172) (lf 7047028777) (lf 7047028777))) (node (node (lf 95118293049483) (lf 864780749122306076) (lf 8560181053094384680996) (lf 95118293049483)) (node (lf 12148170899) (lf 7822203199355556839452) (lf 12148170899) (lf 12148170899)) (node (lf 663625) (lf 1071941932593037320) (lf 663625) (lf 663625)) (node (lf 16443547861) (lf 1130537662727225452) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957885309074) (lf 1008900880973979692) (lf 1044942872669519940) (lf 7822230220957885309074)) (node (lf 35737953558553) (lf 900825483422728232) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348809) (lf 16845537300) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304291655872) (lf 8781532959386884407304) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 990895282651873428) (lf 963877535526600768) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341879) (lf 6715425586424339398702) (lf 8523341879) (lf 8523341879)) (node (lf 843843) (lf 16375832692) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 129752305074196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3441023) (lf 114362497499206) (lf 2617434119)) (node (lf 3020251173) (lf 7084369463003828371480) (lf 3020251173) (lf 3020251173)) (node (lf 128107132035271) (lf 7896161332227578953792) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315497005) (lf 936857584546742342) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026924173) (lf 1008913529384468508) (lf 828753596807315494) (lf 14026924173)) (node (lf 99517816152213) (lf 8265006121918684200988) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 1130493675819008012) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 666607517547266056) (lf 16577781975) (lf 16577781975))) (node (node (lf 118207768879251) (lf 819754099167117364) (lf 9076734941847163109446) (lf 118207768879251)) (node (lf 12416622745) (lf 1008922871206674472) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 1130531059751780372) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 1153049057083326472) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 116553870311491) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 8265006131814288850990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 1062939682415673380) (lf 1925283) (lf 1925283)) (node (lf 3342663) (lf 107762206408726) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 7674737329858134196246) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 1144031961552699459) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 7379562419573154644020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 1130531060959739942) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205152083657170950) (lf 900803493190197272) (lf 130857453863016) (lf 9740205152083657170950)) (node (lf 7449468967) (lf 9371900836136794882072) (lf 7449468967) (lf 7449468967)) (node (lf 42336231399437) (lf 9371909876321398472788) (lf 42336231399437) (lf 42336231399437)) (node (lf 139654017663150) (lf 1062963871671484496) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 29138736029715) (lf 10939367464) (lf 8707746009480191049784) (lf 29138736029715)) (node (lf 31339772698647) (lf 94563100622888) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 1107970729880502284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753999134904) (lf 6125057697579801018376) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 48929945329673) (lf 1144021519816441908) (lf 8781713142954398154832) (lf 48929945329673)) (node (lf 2056363) (lf 8264952087519248678956) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 1130531059885998102) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 130851414065166) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3178857) (lf 17181212708) (lf 872488965)) (node (lf 3825541159) (lf 810731499300388888) (lf 3825541159) (lf 3825541159)) (node (lf 963880284776317062) (lf 8265105214304626065460) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 101165472350264) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 107212853018652) (lf 8707610890496253411364) (lf 11476770955)) (node (lf 4362461229) (lf 7084324429206577840156) (lf 4362461229) (lf 4362461229)) (node (lf 7449698375) (lf 1130504670667014152) (lf 7449698375) (lf 7449698375)) (node (lf 16443662547) (lf 138005219033176) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321931657349) (lf 810742495423397932) (lf 1153052358839484472) (lf 86321931657349)) (node (lf 135801968320663) (lf 900818886352863272) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 1130517865209397262) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720444884563640382) (lf 1153012773199069192) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1269899) (lf 1144021519950659638) (lf 1153055660998295662) (lf 1269899)) (node (lf 12953559197) (lf 7896107278036934131756) (lf 12953559197) (lf 12953559197)) (node (lf 193520556769360) (lf 13288824902) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162411) (lf 6051207677487115059220) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 134152767569976) (lf 13221601413)) (node (lf 1400875) (lf 7084333434206809341976) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 8265105215404137693238) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541542600) (lf 138001863344196) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293049477) (lf 900827138327379996) (lf 1062939679261392932) (lf 95118293049477)) (node (lf 8929043885775664726162) (lf 7379508363183486566428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223433) (lf 1107970729612066824) (lf 6510223433) (lf 6510223433)) (node (lf 1103514964915290292) (lf 1130538762373087342) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1237015) (lf 819750800632234030) (lf 140750642413636) (lf 1237015)) (node (lf 31339638497305) (lf 1008911876090232872) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287332377) (lf 1130494775867523092) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 8560181037701221892104) (lf 3219847) (lf 3219847))) (node (node (lf 19193315342) (lf 1144019866924638272) (lf 19193315342) (lf 19193315342)) (node (lf 12953575607) (lf 7896017207143898185774) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 2097403) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522881) (lf 17181081620) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134560903) (lf 98966985793588) (lf 130855172161606) (lf 10134560903)) (node (lf 3020201997) (lf 8264961083723387158552) (lf 3020201997) (lf 3020201997)) (node (lf 114912455598217) (lf 9371909865326282195008) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307833233580) (lf 1044943975603830854) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114358739894408) (lf 94568939094056) (lf 9002839861568947552294) (lf 114358739894408)) (node (lf 134702859493557) (lf 7896107269240841109532) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327403610181) (lf 1130504670935449612) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310421687) (lf 6789077433839769534472) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118209782145171) (lf 900818886352863267) (lf 140750776631366) (lf 118209782145171)) (node (lf 499763) (lf 1144037459110920232) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 1130537656821645332) (lf 1827019) (lf 1827019)) (node (lf 3522827) (lf 107761535320076) (lf 3522827) (lf 3522827))) (node (node (lf 88255274414894044227608610) (lf 123156241842252) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441906360) (lf 8265042160611307880494) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876069) (lf 1098968479434702884) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 127553416003606) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 8781695096670051434518) (lf 1597573)) (node (lf 127005875364007) (lf 1144037463741677664) (lf 127005875364007) (lf 127005875364007)) (node (lf 954873085387358340) (lf 8265006135112823734324) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15369543845) (lf 1130534359494672422) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370119) (lf 107212584878104) (lf 130857722298476) (lf 110511187370119)) (node (lf 96218744414351) (lf 783712100156768284) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132458639373) (lf 698136016694919176) (lf 51132458639373) (lf 51132458639373)) (node (lf 909421) (lf 1098992668690514000) (lf 909421) (lf 909421))) (node (node (lf 29138736029701) (lf 116561319460904) (lf 1153030368606601272) (lf 29138736029701)) (node (lf 65424633159703) (lf 1144008871808172072) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587159) (lf 10403037198) (lf 48934106587159) (lf 48934106587159)) (node (lf 2089211) (lf 8707601867903835865096) (lf 2089211) (lf 2089211))) (node (node (lf 84122774184073) (lf 900827140072210486) (lf 1062977062656868440) (lf 84122774184073)) (node (lf 4362575925) (lf 7822239236948668891180) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 1130537656955863062) (lf 15101305045) (lf 15101305045)) (node (lf 3490079) (lf 8781388847497343172622) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 127554489745446) (lf 1409392645)) (node (lf 57728185999399) (lf 83567984312344) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 864791189114060854) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1071957876786708536) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 783715955829489692) (lf 828752497295687716) (lf 1155085)) (node (lf 532527) (lf 7895981168451274506268) (lf 532527) (lf 532527)) (node (lf 1504262754050588742) (lf 1130512367248523272) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 2007157) (lf 1071984265065775208) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235077) (lf 864785697394393132) (lf 8707755023276515573828) (lf 117108257235077)) (node (lf 9076626847213796245654) (lf 1008905279020367912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999917328870719638) (lf 1130531059349127182) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445881521099734106302) (lf 8560117987306438590472) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1279072873654419468) (lf 900827140743299136) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 864795044384964764) (lf 963864884029259820) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123709958095056) (lf 1269848) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359031) (lf 1153003977911222292) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3416479) (lf 114362363281476) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 9371729699350954491928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 7822320312737077985344) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 1130533261996294212) (lf 15906726091) (lf 15906726091))) (node (node (lf 122891) (lf 954848888547205148) (lf 8781695104366632828964) (lf 122891)) (node (lf 64325255864357) (lf 7084369465202851627036) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 698136016963354636) (lf 5839167571) (lf 5839167571)) (node (lf 13798732086116386390102) (lf 140753864188020) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 47832447000599) (lf 900815587818102830) (lf 8781713136357328388164) (lf 47832447000599)) (node (lf 106115288719541) (lf 963880277192015912) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691760790363645214744) (lf 1130511268542185492) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326211) (lf 936823495189987336) (lf 3326211) (lf 3326211))) (node (node (lf 1335331) (lf 954873083104755784) (lf 1335331) (lf 1335331)) (node (lf 17114325175) (lf 7379517380278345973806) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 1130504672546062372) (lf 1876163) (lf 1876163)) (node (lf 3227973) (lf 1153022669609173012) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208351879) (lf 107212584583192) (lf 127557308317776) (lf 11208351879)) (node (lf 130303739125925) (lf 7896071238244798824472) (lf 130303739125925) (lf 130303739125925)) (node (lf 936859236700815496) (lf 7896161336625625464904) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 1071965573368102982) (lf 1957999) (lf 1957999))) (node (node (lf 13959790728) (lf 107214061027368) (lf 8560226090190170095654) (lf 13959790728)) (node (lf 103915996881045) (lf 963856087936237596) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632900) (lf 1130512367516958732) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372058511608756486326) (lf 91268592222216) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963870386017198226) (lf 98966985867316) (lf 8781713137456840015942) (lf 963870386017198226)) (node (lf 1548467) (lf 7379481350381815316524) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 16845553686) (lf 2056403) (lf 2056403)) (node (lf 3522835) (lf 135249326424076) (lf 3522835) (lf 3522835))) (node (node (lf 99517413499013) (lf 139651063988300) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 1008901980485681198) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 140748495478820) (lf 7047258149) (lf 7047258149)) (node (lf 3457359) (lf 17181098006) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 1153011674626949142) (lf 90119)) (node (lf 1026915284114751620) (lf 1008922877850550356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 8265105211006091182126) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 891803996086911014) (lf 7852564517) (lf 7852564517))) (node (node (lf 7305658333200028598407) (lf 819744752580083736) (lf 15570108504) (lf 7305658333200028598407)) (node (lf 1062952877763674276) (lf 9371846792941266337816) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5167996939) (lf 9371954905720602493000) (lf 5167996939) (lf 5167996939)) (node (lf 8523735147) (lf 1130538759688732742) (lf 8523735147) (lf 8523735147))) (node (node (lf 12013707411) (lf 100066497314856) (lf 8707908129171172032550) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 9371909845535072895004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 1130531059214909452) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249001657) (lf 9127526408) (lf 17249001657) (lf 17249001657))) (node (node (lf 13745439023113) (lf 963877534721294388) (lf 1062963868517204048) (lf 13745439023113)) (node (lf 1564843) (lf 9371729710346070769708) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 1130511268676403222) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 90169483231246) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3490145) (lf 114360215797796) (lf 1204363)) (node (lf 1035923583015338118) (lf 7084252369413516525592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839069255) (lf 8265042163909842763828) (lf 5839069255) (lf 5839069255)) (node (lf 7047274567) (lf 140748629696550) (lf 7047274567) (lf 7047274567))) (node (node (lf 900803497552822404) (lf 963877532842246168) (lf 17181818990) (lf 900803497552822404)) (node (lf 131404458745999) (lf 954848888546983964) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114947084) (lf 10402988040) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893033) (lf 138004279394392) (lf 893033) (lf 893033))) (node (node (lf 83418980840614172431630340) (lf 139648916504616) (lf 1062950674377670712) (lf 83418980840614172431630340)) (node (lf 93696104730988573316399126) (lf 95662612267048) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426781003799) (lf 828747553117241358) (lf 65426781003799) (lf 65426781003799)) (node (lf 208914994659388) (lf 7231871349203642138632) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 84122707067016) (lf 954870335600754742) (lf 140753326932056) (lf 84122707067016)) (node (lf 4094074909) (lf 864785691555921964) (lf 4094074909) (lf 4094074909)) (node (lf 17114603743) (lf 16845668388) (lf 17114603743) (lf 17114603743)) (node (lf 3260709) (lf 936826793724870670) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3162487) (lf 107764488110136) (lf 4630814725)) (node (lf 31338833158153) (lf 7084324427007554584600) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852103) (lf 7896107283534492270646) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781927) (lf 140749837656120) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797121271134789636) (lf 819744752848519196) (lf 8560172045895129923620) (lf 9887797121271134789636)) (node (lf 1466419) (lf 7084333436405832597532) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 1130531058946473992) (lf 6510223437) (lf 6510223437)) (node (lf 13724904574675183108148) (lf 140754334580840) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136283269) (lf 954857689941966892) (lf 8707800059272789360708) (lf 117110136283269)) (node (lf 31339772813353) (lf 963870381587218472) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348821) (lf 1130538755930636302) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249067201) (lf 882780299661443080) (lf 17249067201) (lf 17249067201))) (node (node (lf 121506572181645) (lf 954868679756505152) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523358271) (lf 8265105209906579554348) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 16846258284) (lf 843877) (lf 843877)) (node (lf 3359035) (lf 114359142055956) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543626759) (lf 3359103) (lf 134153572876356) (lf 1543626759)) (node (lf 15772016811) (lf 7896017195049270280216) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 963875879145537600) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742797) (lf 1107993270875504708) (lf 7315742797) (lf 7315742797))) (node (node (lf 11745222791) (lf 1008892084880695324) (lf 7231952430489609371686) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 864776895462899740) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 1130485979237498892) (lf 16309215443) (lf 16309215443)) (node (lf 17114783975) (lf 6124958618387998687240) (lf 17114783975) (lf 17114783975))) (node (node (lf 5838921751) (lf 1144009973803499566) (lf 8560226107782356140102) (lf 5838921751)) (node (lf 12416639129) (lf 123151745384488) (lf 12416639129) (lf 12416639129)) (node (lf 190221686292554) (lf 85222083985428) (lf 190221686292554) (lf 190221686292554)) (node (lf 3514795) (lf 140746615881736) (lf 3514795) (lf 3514795))) (node (node (lf 1351843) (lf 1008916280780783688) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 864786791067549742) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 90170356072484) (lf 1892515) (lf 1892515)) (node (lf 3211591) (lf 1153051256911921172) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3277145) (lf 8781478923887937257494) (lf 286739)) (node (lf 30239724216359) (lf 1008923970718318659) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943860034904130) (lf 7379517383576880857140) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241477) (lf 91269867700262) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740205143286557491204) (lf 864774695835664408) (lf 16509747288) (lf 9740205143286557491204)) (node (lf 1062952877763625100) (lf 1143997876692156440) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388921925) (lf 1144031961552699468) (lf 44535388921925) (lf 44535388921925)) (node (lf 139654017663206) (lf 138002668650576) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7748434236364146507923) (lf 109962102112296) (lf 7305793459875714990136) (lf 7748434236364146507923)) (node (lf 1499191) (lf 819749693805658152) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 1130534357749841932) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443580601) (lf 134149546344456) (lf 16443580601) (lf 16443580601))) (node (node (lf 48929945346057) (lf 1008913530995081268) (lf 8707908152260916215888) (lf 48929945346057)) (node (lf 1466523) (lf 810742496027377708) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 85222218203158) (lf 6510321693) (lf 6510321693)) (node (lf 3473693) (lf 114358739402766) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3195235) (lf 130852890460196) (lf 1597587)) (node (lf 31338833174565) (lf 8264843990133075312664) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023060679) (lf 1008905279020564532) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 1130512370469748792) (lf 7449927719) (lf 7449927719))) (node (node (lf 5033271307) (lf 1143997876692082712) (lf 6789149506826970382372) (lf 5033271307)) (node (lf 1071961176664260750) (lf 6420241642551826022428) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7449747527) (lf 747682759421771784) (lf 7449747527) (lf 7449747527)) (node (lf 7986913395) (lf 134150821412952) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626131) (lf 878297596391964716) (lf 8781695115361749106744) (lf 99516339626131)) (node (lf 135802102669479) (lf 1144009971319816232) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104419557713788950) (lf 891797947900542990) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 210015244697710) (lf 8560036922513145774088) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 101165338624136) (lf 1008913531129298998) (lf 1153052362060709992) (lf 101165338624136)) (node (lf 499741) (lf 9371810775139363586092) (lf 499741) (lf 499741)) (node (lf 1585320401323098192) (lf 16845832248) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3211559) (lf 140747018534926) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3309943) (lf 127555697705016) (lf 13221568645)) (node (lf 7046897705) (lf 8264916047727113371672) (lf 7046897705) (lf 7046897705)) (node (lf 48933166964745) (lf 963870381587398710) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282128667113555558440) (lf 936856485035114564) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10537246853) (lf 864776894858919964) (lf 9076689887159191650340) (lf 10537246853)) (node (lf 16308936883) (lf 8264925057125391384604) (lf 16308936883) (lf 16308936883)) (node (lf 794705) (lf 1130534357481406472) (lf 794705) (lf 794705)) (node (lf 16443547829) (lf 1099009161364930670) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230218758660702340) (lf 1008913530458210348) (lf 1062957271447437380) (lf 7822230218758660702340)) (node (lf 31339772715033) (lf 105558217064488) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287348761) (lf 738675560972320788) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 1153029265873731592) (lf 3162371) (lf 3162371))) (node (node (lf 990895282651873420) (lf 1008911876090257472) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516143) (lf 7084360467899201519662) (lf 516143) (lf 516143)) (node (lf 843811) (lf 16846323828) (lf 843811) (lf 843811)) (node (lf 3375425) (lf 130851816718356) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764917767) (lf 3473791) (lf 13288276038) (lf 4764917767)) (node (lf 3020251149) (lf 819738700165857304) (lf 3020251149) (lf 3020251149)) (node (lf 114912455614601) (lf 8265096213702441074752) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315497005) (lf 1130517868967493702) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026924169) (lf 1144003926019784732) (lf 8560118003799113007142) (lf 14026924169)) (node (lf 134702322573477) (lf 9371810766343270563868) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972369477) (lf 747682759690207244) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781943) (lf 9002677715489687502856) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615582834823) (lf 878301994975412276) (lf 1044943972181147718) (lf 100615582834823)) (node (lf 12953526425) (lf 1144030862041055272) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 1130533258775068692) (lf 2056413) (lf 2056413)) (node (lf 3260681) (lf 1153051256106614792) (lf 3260681) (lf 3260681))) (node (node (lf 1351717) (lf 116561319460940) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 9371810776238875213870) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 1130533259848810532) (lf 1990851) (lf 1990851)) (node (lf 3375437) (lf 108861718052886) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 936831191771381782) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 1144031966183538774) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 864790089602433076) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 1062940781927301158) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205152083657170948) (lf 83567984271384) (lf 134155988795496) (lf 9740205152083657170948)) (node (lf 7449468943) (lf 8265105198911463276568) (lf 7449468943) (lf 7449468943)) (node (lf 59928820162629) (lf 9371954912317672259668) (lf 59928820162629) (lf 59928820162629)) (node (lf 139654017630382) (lf 1130533262801600592) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46731190509587) (lf 13086851112) (lf 1153029269094957112) (lf 46731190509587)) (node (lf 65424767508519) (lf 954857684640038952) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653250196) (lf 140747891376140) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 135256306679992) (lf 6789140484234552836104) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 48932092846101) (lf 864791188510081078) (lf 1153051260938453072) (lf 48932092846101)) (node (lf 2056347) (lf 9371756731943835041836) (lf 2056347) (lf 2056347)) (node (lf 761933) (lf 1130533258909286422) (lf 761933) (lf 761933)) (node (lf 3408159) (lf 135249460641806) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 101166210285606) (lf 1409359877)) (node (lf 2751782921) (lf 819738698689347608) (lf 2751782921) (lf 2751782921)) (node (lf 1035937878814244998) (lf 9371909858729212428340) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 138001058037816) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 774708756574732316) (lf 8781397866791225835556) (lf 13624254603)) (node (lf 385069) (lf 7379472334386467536924) (lf 385069) (lf 385069)) (node (lf 5033746447) (lf 882790748243132424) (lf 5033746447) (lf 5033746447)) (node (lf 16443662515) (lf 17181139032) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339658901) (lf 819749701120606252) (lf 1153055657374416952) (lf 99516339658901)) (node (lf 7010591510958326464662) (lf 98961147199528) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 85221681332238) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358953199) (lf 7231952413996934955016) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1286173) (lf 900825483422728227) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 8265042159511796252716) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 16845946950) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195179) (lf 6124994653782087483412) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 135252279214136) (lf 11074183301)) (node (lf 3154485291) (lf 7379481339386699038744) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 9371909859828724056118) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 1044942876092203076) (lf 1925227) (lf 1925227))) (node (node (lf 774704907278172292) (lf 85767007789084) (lf 1107975676206186532) (lf 774704907278172292)) (node (lf 1482805) (lf 7896017197248293535772) (lf 1482805) (lf 1482805)) (node (lf 15101206729) (lf 1130538755527983112) (lf 15101206729) (lf 15101206729)) (node (lf 2023543) (lf 140753461534830) (lf 2023543) (lf 2023543))) (node (node (lf 1677910035) (lf 864786796906020910) (lf 8707908145663846449220) (lf 1677910035)) (node (lf 35737953443865) (lf 1144019866924613672) (lf 35737953443865) (lf 35737953443865)) (node (lf 12691792317210438565960) (lf 828747553519894548) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260675) (lf 8707754990291166740488) (lf 3260675) (lf 3260675))) (node (node (lf 19193643030) (lf 1144021520621748288) (lf 19193643030) (lf 19193643030)) (node (lf 12953575599) (lf 8264952088618760306734) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 747687708499165220) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 6125057704176870785044) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 734172511369134104) (lf 135253218738246) (lf 11208302727)) (node (lf 7315234853) (lf 7379562404179991855128) (lf 7315234853) (lf 7315234853)) (node (lf 128106595131529) (lf 9371954901322555981888) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906717868) (lf 1130531063107223622) (lf 15906717868) (lf 15906717868))) (node (node (lf 114358739894408) (lf 107213926793256) (lf 1153022670817132582) (lf 114358739894408)) (node (lf 101716973625493) (lf 8265042150715703230492) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 882790748511567884) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310323415) (lf 675614716802023432) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782145159) (lf 900818892459933748) (lf 8707908146763358076998) (lf 118209782145159)) (node (lf 516147) (lf 6641611587432091074604) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 1130538756333289492) (lf 2056415) (lf 2056415)) (node (lf 3178765) (lf 108861046964236) (lf 3178765) (lf 3178765))) (node (node (lf 88255274378863047984037892) (lf 123151745384515) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 9371846805035894243374) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1130537657895387172) (lf 7315726437) (lf 7315726437)) (node (lf 3490125) (lf 129752439291926) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1153051257046138902) (lf 1138823)) (node (lf 127005338427527) (lf 702645107438092312) (lf 127005338427527) (lf 127005338427527)) (node (lf 1026930679425286276) (lf 9371810779537410097204) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041038983332) (lf 1098969578946330662) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10268778629) (lf 954852741401444376) (lf 134156257230956) (lf 10268778629)) (node (lf 131403384971431) (lf 810733698323644444) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 698139315229851656) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449944145) (lf 1130537660848177232) (lf 7449944145) (lf 7449944145))) (node (node (lf 46732801155093) (lf 117660831105064) (lf 936849883469054008) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 810743593928343592) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254343) (lf 16845488142) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056435) (lf 8781388844198808289288) (lf 2056435) (lf 2056435))) (node (node (lf 101715094462613) (lf 100060658950198) (lf 1071984262045827160) (lf 101715094462613)) (node (lf 4362575917) (lf 7896026213243641315372) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1107970730551590934) (lf 15101304989) (lf 15101304989)) (node (lf 3522847) (lf 1153011674090078222) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 129753513033766) (lf 2483134469)) (node (lf 57727112241161) (lf 963853888912687128) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 7896071254737473241142) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 1130534360702631992) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932939) (lf 783712101566103580) (lf 8560118002699601379364) (lf 42333143932939)) (node (lf 4362444841) (lf 8264916049926136627228) (lf 4362444841) (lf 4362444841)) (node (lf 1504246260973486094) (lf 936833943771676680) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7852679253) (lf 1130534363923857512) (lf 7852679253) (lf 7852679253))) (node (node (lf 117110136316053) (lf 900814488306475052) (lf 8781541999571487998020) (lf 117110136316053)) (node (lf 9076653869361651826838) (lf 1144013269854748712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 1062934733740933134) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445881521099733975230) (lf 8707691939896383438856) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1279072875734867988) (lf 105564055633984) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1564735) (lf 1008900880974053420) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 2056280) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424567) (lf 90169885884436) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 13154058308) (lf 1006706695)) (node (lf 11745468587) (lf 6715425574329711493144) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 7896107289032050409536) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726059) (lf 1071964473856475204) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154239499) (lf 954870333855924252) (lf 1153049058962374692) (lf 3154239499)) (node (lf 64325255864341) (lf 7896026204447548293148) (lf 64325255864341) (lf 64325255864341)) (node (lf 5704933395) (lf 1130481581190922252) (lf 5704933395) (lf 5704933395)) (node (lf 13798700558169410289718) (lf 140754334679156) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 3691175955) (lf 95668450983982) (lf 1153051260133146692) (lf 3691175955)) (node (lf 101717107974297) (lf 1008916274136809512) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691792317210438467608) (lf 891797948303196180) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3350935) (lf 8560226073697495678984) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 954873085252239432) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 819750794793762862) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 882795697320525860) (lf 1876131) (lf 1876131)) (node (lf 3260741) (lf 8707745989688981749780) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355835527) (lf 774708756306296856) (lf 129756331606096) (lf 13355835527)) (node (lf 103915460010125) (lf 8265006119719660945432) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044945627757707400) (lf 8265096218100487585864) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8523735143) (lf 1130534361642156102) (lf 8523735143) (lf 8523735143))) (node (node (lf 1204243) (lf 98959536488483) (lf 8781587019075087368230) (lf 1204243)) (node (lf 134702859460757) (lf 1008892084881031196) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762089264516544363790356) (lf 936833944040112140) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17249001717) (lf 101164197019656) (lf 17249001717) (lf 17249001717))) (node (node (lf 7896026202252887867526) (lf 107214463926324) (lf 1153051260267364422) (lf 7896026202252887867526)) (node (lf 1548459) (lf 783720898263105580) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 738675561106538518) (lf 1728667) (lf 1728667)) (node (lf 3195157) (lf 1153011673955860492) (lf 3195157) (lf 3195157))) (node (node (lf 125906229502117) (lf 963886874261880899) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 1144009971320061998) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 828753601303609382) (lf 7852630117) (lf 7852630117)) (node (lf 3342675) (lf 6789140491931134230550) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 155655) (lf 3473751) (lf 7674674279463350894614) (lf 155655)) (node (lf 1026919682161262724) (lf 1144030864524427348) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412161093) (lf 9371909855430677545006) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1130512369261789222) (lf 6778560549) (lf 6778560549))) (node (node (lf 1122313) (lf 819738699561877528) (lf 15838576728) (lf 1122313)) (node (lf 1062944631225090188) (lf 954846689524023320) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 876619) (lf 963886874261880908) (lf 876619) (lf 876619)) (node (lf 8523735087) (lf 140750777180230) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161191059) (lf 100060054863912) (lf 1153049059096592422) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 9371954881531346681884) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 1062934733606715404) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577798329) (lf 127552476479496) (lf 16577798329) (lf 16577798329))) (node (node (lf 31337759301653) (lf 1008905279020367907) (lf 1071971067906162768) (lf 31337759301653)) (node (lf 1564827) (lf 6715425585324827770924) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 891797948437413910) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 91268994875406) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3514795) (lf 11006574628) (lf 1335435)) (node (lf 1035927981061849222) (lf 7379400274593406222360) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6912925767) (lf 9371846808334429126708) (lf 6912925767) (lf 6912925767)) (node (lf 7047274535) (lf 882806692436803640) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 1008889885857701912) (lf 135256305746036) (lf 1138699)) (node (lf 855780147877691534) (lf 963856087935942684) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939107644646129676) (lf 16845438984) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893009) (lf 138004547862616) (lf 893009) (lf 893009))) (node (node (lf 86321931657363) (lf 139651063988264) (lf 1107986671322464312) (lf 86321931657363)) (node (lf 101717107957927) (lf 954858784151683112) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 1130504671069667342) (lf 65426780905495) (lf 65426780905495)) (node (lf 208914457788476) (lf 7305658325498614562824) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 101165338640532) (lf 963870386754863158) (lf 140753863868504) (lf 101165338640532)) (node (lf 499765) (lf 7822284272944942678060) (lf 499765) (lf 499765)) (node (lf 17114587351) (lf 11141341222) (lf 17114587351) (lf 17114587351)) (node (lf 3309861) (lf 8560226076996030562318) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3211639) (lf 108863999754296) (lf 9463472261)) (node (lf 57728185999397) (lf 7379472332187444281368) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 8265042165009354391606) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 140754334187576) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537246859) (lf 819740898585133084) (lf 1153029267752779812) (lf 10537246859)) (node (lf 3691421747) (lf 7379481341585722294300) (lf 3691421747) (lf 3691421747)) (node (lf 663629) (lf 1062934733338279944) (lf 663629) (lf 663629)) (node (lf 16443662549) (lf 1071986464089030764) (lf 16443662549) (lf 16443662549))) (node (node (lf 6641530511650192507012) (lf 963864884029186092) (lf 8781587035567761784900) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 1008906378532012072) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603593) (lf 698140415546802196) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304358772929) (lf 8560172030501967134728) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 846763051944411276) (lf 954870336271843392) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309039) (lf 9371909854331165917228) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 15973179502) (lf 942181) (lf 942181)) (node (lf 3391803) (lf 9932832788) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 135253084520516) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 8264952076524132401176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 1008911876090331200) (lf 128106595147973) (lf 128106595147973)) (node (lf 893005) (lf 1130538759554515012) (lf 893005) (lf 893005))) (node (node (lf 95667109314694) (lf 1008895937198424092) (lf 7305739406784581795878) (lf 95667109314694)) (node (lf 93091568025198314593222676) (lf 7822284264148849655836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 10403020812) (lf 14430134419) (lf 14430134419)) (node (lf 17114783959) (lf 5534689829625983565832) (lf 17114783959) (lf 17114783959))) (node (node (lf 84023517546404981246148614) (lf 1144009971319988270) (lf 8707800060372300988486) (lf 84023517546404981246148614)) (node (lf 106115288703129) (lf 139646433067048) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827037) (lf 137998642118676) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 8707908112678497615880) (lf 3547567) (lf 3547567))) (node (node (lf 1368227) (lf 1144024264971190339) (lf 1368227) (lf 1368227)) (node (lf 141300197728441) (lf 7822284274044454305838) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 137999715860516) (lf 1990891) (lf 1990891)) (node (lf 3260743) (lf 1153055654958497812) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3293529) (lf 1153022669743390742) (lf 548883)) (node (lf 30239321546759) (lf 1008923977362178134) (lf 30239321546759) (lf 30239321546759)) (node (lf 97926681079912863791333380) (lf 819754093328646196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 137999850078246) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740205152082650513412) (lf 878307490654584856) (lf 2097240) (lf 9740205152082650513412)) (node (lf 1433647) (lf 7896161310237346398232) (lf 1433647) (lf 1433647)) (node (lf 59928820162635) (lf 1144037459110920268) (lf 59928820162635) (lf 59928820162635)) (node (lf 1144045712696983726) (lf 1044949473161969744) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220629) (lf 109964249595944) (lf 7674728341350577111096) (lf 1220629)) (node (lf 31339772796967) (lf 864785690750451752) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364884) (lf 1098963530625744908) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17248886969) (lf 135249057988616) (lf 17248886969) (lf 17248886969))) (node (node (lf 48932092846103) (lf 1144013272338382900) (lf 8781695128555888640080) (lf 48932092846103)) (node (lf 2056371) (lf 7822230229749414133804) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 137998776336406) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 9530179598) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 134151425392676) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 9371648634557661675544) (lf 22542605918217) (lf 22542605918217)) (node (lf 118210990497927) (lf 1144013269854945332) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 936849887965347896) (lf 7986798663) (lf 7986798663))) (node (node (lf 9814001136676590682123) (lf 1144021517937393688) (lf 747687704002871332) (lf 9814001136676590682123)) (node (lf 1071961176664227982) (lf 6641602571436743295004) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436399631) (lf 1130494775062216712) (lf 5436399631) (lf 5436399631)) (node (lf 7986896979) (lf 138005084799064) (lf 7986896979) (lf 7986896979))) (node (node (lf 117108525670547) (lf 810742494416699427) (lf 8781713129760258621496) (lf 117108525670547)) (node (lf 135802102669463) (lf 819754091852234792) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 1130512367651176462) (lf 135804116164807) (lf 135804116164807)) (node (lf 210015244697662) (lf 8707610875103090622472) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1286299) (lf 1144014371850010678) (lf 1153052362329145452) (lf 1286299)) (node (lf 12953559221) (lf 900814488574951468) (lf 12953559221) (lf 12953559221)) (node (lf 193520556802136) (lf 13154607172) (lf 193520556802136) (lf 193520556802136)) (node (lf 3309863) (lf 1153049057485979662) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3342711) (lf 129754720993336) (lf 10000375941)) (node (lf 7046766601) (lf 9371720692151699734552) (lf 7046766601) (lf 7046766601)) (node (lf 57729259986953) (lf 1008906378532192310) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 1130517868833275972) (lf 15638257865) (lf 15638257865))) (node (node (lf 11610988677) (lf 878307490923020316) (lf 1153030367264423972) (lf 11610988677)) (node (lf 12282388627) (lf 9371729701549977747484) (lf 12282388627) (lf 12282388627)) (node (lf 5436448841) (lf 1098963530357309448) (lf 5436448841) (lf 5436448841)) (node (lf 16443416757) (lf 1130537662861443182) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957683957892) (lf 1144008874291871788) (lf 1071964470836396100) (lf 7822230220957683957892)) (node (lf 35737953542185) (lf 954868679756480552) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106505241) (lf 1130493676355878932) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 7674737322161552801800) (lf 3187075) (lf 3187075))) (node (node (lf 8117414155484147122316) (lf 1008913531800387648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341871) (lf 7379508373079091216430) (lf 8523341871) (lf 8523341871)) (node (lf 876611) (lf 16510050422) (lf 876611) (lf 876611)) (node (lf 3408193) (lf 134150351650836) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 127556637229126) (lf 4765048839)) (node (lf 7315234859) (lf 7822239225953552613400) (lf 7315234859) (lf 7315234859)) (node (lf 128106595147913) (lf 9371900858127027437632) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906717924) (lf 108862053744710) (lf 15906717924) (lf 15906717924))) (node (node (lf 14026907785) (lf 1144000075715338268) (lf 8707691956389057855526) (lf 14026907785)) (node (lf 103916265447589) (lf 900805692481929244) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 1130494775330652172) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 1153002877594271752) (lf 16577650871) (lf 16577650871))) (node (node (lf 118207768879239) (lf 864790095440904244) (lf 1062958370959065158) (lf 118207768879239)) (node (lf 864792845495992472) (lf 1008923970718318632) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810587) (lf 1071941933398343700) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 1153055654153191432) (lf 3293449) (lf 3293449))) (node (node (lf 29140078370853) (lf 117653516156995) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441922748) (lf 900815588086579246) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990819) (lf 1071946881670430756) (lf 1990819) (lf 1990819)) (node (lf 3391821) (lf 114359276273686) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 9076734915458884042774) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 1144037459110920227) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 7822284277342989189172) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547845) (lf 1130533259983028262) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268778631) (lf 89620398833688) (lf 135255500439656) (lf 10268778631)) (node (lf 25841409253391) (lf 9371954879332323426328) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 698134917183275016) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976937) (lf 1071971070926241872) (lf 7449976937) (lf 7449976937))) (node (node (lf 29139004497941) (lf 116553870016547) (lf 7674737348549831868472) (lf 29139004497941)) (node (lf 65424767508503) (lf 963864884028997672) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 698139315632504846) (lf 1761367) (lf 1761367)) (node (lf 140753999036600) (lf 738665111585325064) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 48932092846089) (lf 878307492667850806) (lf 1153052360450097232) (lf 48932092846089)) (node (lf 9224227824150015983770) (lf 7084369473998944649260) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 1071941933532561430) (lf 6241755165) (lf 6241755165)) (node (lf 3440927) (lf 6125057700878335901710) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483101701) (lf 3260777) (lf 114360350015526) (lf 2483101701)) (node (lf 7046766631) (lf 864774695634141208) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 9371954894725486215220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1130531062167699512) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 774704902311346204) (lf 9002758795676143108132) (lf 13624270987)) (node (lf 4362461225) (lf 774704902915325980) (lf 4362461225) (lf 4362461225)) (node (lf 7449698319) (lf 1130511267736879112) (lf 7449698319) (lf 7449698319)) (node (lf 16577880275) (lf 1062977065811017832) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525703317) (lf 878301994438541356) (lf 891820484265033796) (lf 117108525703317)) (node (lf 9076653869361651925158) (lf 954862082686615592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 137998239465486) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358887647) (lf 7305739390291907379208) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 33537050976269) (lf 900825489529700416) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685058205) (lf 9371846803936382615596) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474257) (lf 13959913552) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375413) (lf 6789077440436839301140) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 17181376568) (lf 13221666949)) (node (lf 3020251147) (lf 783709903146827800) (lf 3020251147) (lf 3020251147)) (node (lf 57730333745221) (lf 9371954895824997842998) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 1130531062973005892) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 107212853313564) (lf 140748494929956) (lf 1171471)) (node (lf 64324987412501) (lf 8264952078723155656732) (lf 64324987412501) (lf 64324987412501)) (node (lf 15034097864) (lf 140747891343368) (lf 15034097864) (lf 15034097864)) (node (lf 69826975260727) (lf 1108019659154571380) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 3691192343) (lf 900815587817930787) (lf 8781695121958818873412) (lf 3691192343)) (node (lf 11511025036863824265240) (lf 109956263641128) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103971162662587912732344344) (lf 1130504671472320532) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3285391) (lf 8781541966586139164680) (lf 3285391) (lf 3285391))) (node (node (lf 19193643022) (lf 109956263641155) (lf 19193643022) (lf 19193643022)) (node (lf 17114341567) (lf 9371756733043346669614) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 1130494776941264932) (lf 1925349) (lf 1925349)) (node (lf 3178821) (lf 6789149498030877360148) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355786375) (lf 878287699444989976) (lf 17181491270) (lf 13355786375)) (node (lf 7315234829) (lf 864774696439644184) (lf 7315234829) (lf 7315234829)) (node (lf 128107132035209) (lf 1008916274136842312) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307833233580) (lf 1062958374113345606) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 13959807116) (lf 95660598951971) (lf 1153029267886997542) (lf 13959807116)) (node (lf 134702591025317) (lf 9371846795140289593372) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610133) (lf 1130511268005314572) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310323383) (lf 1153003977105915912) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 819738705199775878) (lf 900818886352986164) (lf 8781695123058330501190) (lf 819738705199775878)) (node (lf 1414164371881738282) (lf 6715398563727063498796) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1826971) (lf 140754333892628) (lf 1826971) (lf 1826971)) (node (lf 3195149) (lf 114358605185036) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414891845003001860) (lf 123158389325900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 954858784151928878) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1107975678689460260) (lf 7852597349) (lf 7852597349)) (node (lf 3359055) (lf 130851950936086) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 91270471270436) (lf 1204359)) (node (lf 127005875298439) (lf 6346382606463792283672) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670170696942895236) (lf 900818886621462580) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1130537658029604902) (lf 1892455) (lf 1892455))) (node (node (lf 13490004101) (lf 954870333587488792) (lf 135255768875116) (lf 13490004101)) (node (lf 105015105872015) (lf 864776894657396764) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947140) (lf 1130484879457419272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909417) (lf 1130538760359821392) (lf 909417) (lf 909417))) (node (node (lf 29139004465157) (lf 123151745089571) (lf 8560226100085774745656) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 819750793317302312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 738675560569667598) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056427) (lf 9002749773083725561864) (lf 2056427) (lf 2056427))) (node (node (lf 101715094462601) (lf 107214598144054) (lf 140753058463832) (lf 101715094462601)) (node (lf 4362575901) (lf 8264961094718503436332) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 1130538756467507222) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 7674737325460087685134) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 130853024677926) (lf 4630618117)) (node (lf 3825541157) (lf 1008889885857480728) (lf 3825541157) (lf 3825541157)) (node (lf 48933166964805) (lf 8265006136212335362102) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 1130537659237564472) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957888517) (lf 878297595318222876) (lf 8707691955289546227748) (lf 24740957888517)) (node (lf 368681) (lf 9371720694350722990108) (lf 368681) (lf 368681)) (node (lf 1504262754050588686) (lf 1130517864806744072) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7852679221) (lf 1130537662458789992) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516339626117) (lf 94568939356204) (lf 1153030369411907652) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 864791188308672552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 1071941932995690510) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445881521099197104318) (lf 8781478916191355863048) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1279072875734867980) (lf 105558217089088) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4362592311) (lf 1144008871808434220) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942032) (lf 15570526312) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178809) (lf 101165002326036) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1543577607) (lf 3473789) (lf 127556503011396) (lf 1543577607)) (node (lf 11611234443) (lf 7084360455804573614104) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 8265042170506912530496) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943819) (lf 1130534361507938372) (lf 16040943819) (lf 16040943819))) (node (node (lf 122887) (lf 963859940924637212) (lf 1153051257985663012) (lf 122887)) (node (lf 64324987297813) (lf 8264961085922410414108) (lf 64324987297813) (lf 64324987297813)) (node (lf 102158438002440724053245970) (lf 698139315498287116) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17114783987) (lf 140753998405750) (lf 17114783987) (lf 17114783987))) (node (node (lf 5838659603) (lf 1008901980485435427) (lf 1153052359644790852) (lf 5838659603)) (node (lf 12416639157) (lf 1144024264971190312) (lf 12416639157) (lf 12416639157)) (node (lf 12691792317210304249880) (lf 1130512368053829652) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3416479) (lf 1044909887320686600) (lf 3416479) (lf 3416479))) (node (node (lf 319523) (lf 963880284506996808) (lf 319523) (lf 319523)) (node (lf 1144019871287656622) (lf 7896026214343152943150) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925351) (lf 1130511269615927332) (lf 1925351) (lf 1925351)) (node (lf 3293509) (lf 8707754996888236507156) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 783709902542848024) (lf 130855843250256) (lf 11208417415)) (node (lf 130304812884133) (lf 9371810764144247308312) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249747592) (lf 9371900862525073948744) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1040495) (lf 1098987171132375110) (lf 1040495) (lf 1040495))) (node (node (lf 1543675923) (lf 98966985670696) (lf 1062940778773020710) (lf 1543675923)) (node (lf 134702322458773) (lf 1144000075715411996) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 85221547114508) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896681) (lf 107761266884616) (lf 16577896681) (lf 16577896681))) (node (node (lf 963870386017198214) (lf 954862087988478004) (lf 1153052359779008582) (lf 963870386017198214)) (node (lf 1548443) (lf 7822203208151649861676) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 1130493676490096662) (lf 2056395) (lf 2056395)) (node (lf 3277077) (lf 1062926485121859596) (lf 3277077) (lf 3277077))) (node (node (lf 125906229436549) (lf 963886881576763476) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630403) (lf 7896161322331974303790) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1130504672680280102) (lf 7315693637) (lf 7315693637)) (node (lf 3424597) (lf 7305649325995941199894) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548871) (lf 3178841) (lf 828744800714293270) (lf 548871)) (node (lf 8412526040113556504708) (lf 1144030862041055299) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 9371954891426951331886) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 936839992360697894) (lf 15906709733) (lf 15906709733))) (node (node (lf 40134926082057) (lf 878301993096364056) (lf 15972810840) (lf 40134926082057)) (node (lf 1062952877763674252) (lf 963853888912982040) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772246155) (lf 1008922871206674508) (lf 15772246155) (lf 15772246155)) (node (lf 140203773485231) (lf 140754334302278) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013723795) (lf 107214597963816) (lf 1153051258119880742) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 783720896249823272) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 1130533258238197772) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248985321) (lf 129751499767816) (lf 17248985321) (lf 17248985321))) (node (node (lf 48929945346069) (lf 1008905283517022260) (lf 1107999865461997648) (lf 48929945346069)) (node (lf 2056383) (lf 7084360466799689891884) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 936833944711200790) (lf 6510321741) (lf 6510321741)) (node (lf 3391773) (lf 107761669537806) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3539297) (lf 127554355527716) (lf 1597579)) (node (lf 8486322024707295297670) (lf 702645109854011416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839052807) (lf 954862082686812212) (lf 5839052807) (lf 5839052807)) (node (lf 7986864231) (lf 1130511270958104632) (lf 7986864231) (lf 7986864231))) (node (node (lf 1006739467) (lf 1008913529116033048) (lf 17181868148) (lf 1006739467)) (node (lf 1071961176664260774) (lf 1008892084880736284) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939109294114897932) (lf 738675560167014408) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 860241) (lf 130852286480472) (lf 860241) (lf 860241))) (node (node (lf 99516071190675) (lf 783720896249823267) (lf 140749837107256) (lf 99516071190675)) (node (lf 105015777091751) (lf 963865983540641832) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419557713788998) (lf 882790748645785614) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1711431637323710524) (lf 7674593206973476683784) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 828746454143238280) (lf 963877534855512118) (lf 8781713156148537688168) (lf 828746454143238280)) (node (lf 4094009373) (lf 7896071249239915102252) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 16845684774) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 1044913185855569934) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 114361557975096) (lf 10000343173)) (node (lf 57727112224777) (lf 774702703892070424) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 9371846809433940754486) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 891820488761327684) (lf 1908841) (lf 1908841))) (node (node (lf 11610988683) (lf 878301993364799516) (lf 891802892078989348) (lf 11610988683)) (node (lf 12282405043) (lf 783712102170083356) (lf 12282405043) (lf 12282405043)) (node (lf 6510223433) (lf 1130533257969762312) (lf 6510223433) (lf 6510223433)) (node (lf 16443662517) (lf 1130534364192292972) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822122132367603810436) (lf 1008900885470511148) (lf 1153035866970128452) (lf 7822122132367603810436)) (node (lf 35737953558569) (lf 1144014369366392872) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106603545) (lf 10403086356) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248821441) (lf 8707745983091911983112) (lf 17248821441) (lf 17248821441))) (node (node (lf 990878240020267148) (lf 963875879145463872) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516151) (lf 9371954890327439704108) (lf 516151) (lf 516151)) (node (lf 827427) (lf 16846274670) (lf 827427) (lf 827427)) (node (lf 3522875) (lf 127553281785876) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764852231) (lf 3408255) (lf 17181474884) (lf 4764852231)) (node (lf 1417261) (lf 9371756720948718764056) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 1144019866924712000) (lf 110514274869385) (lf 110514274869385)) (node (lf 892973) (lf 140750642962500) (lf 892973) (lf 892973))) (node (node (lf 9597722761) (lf 1008892084880957468) (lf 7674674288259443916838) (lf 9597722761)) (node (lf 101716973740197) (lf 7896071240443822080028) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 738675560435449868) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114783927) (lf 81372987424776) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615582834835) (lf 1144021519413788718) (lf 8781587036667273412678) (lf 100615582834835)) (node (lf 12953526453) (lf 963886874261880872) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 1044920335634071572) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 8781695088973470040072) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 1144024269602144328) (lf 1400995) (lf 1400995)) (node (lf 106115624304824) (lf 7896071250339426730030) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 1044925283906158628) (lf 1925315) (lf 1925315)) (node (lf 3293511) (lf 101165136543766) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 1153029266813255702) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1144031964036055126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 8264961099116549947444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 1044926383417786406) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760605869319544422404) (lf 900809545872900120) (lf 129757942218856) (lf 79791760605869319544422404)) (node (lf 3154436111) (lf 8265096191712208519192) (lf 3154436111) (lf 3154436111)) (node (lf 44535388921869) (lf 8265105231896812109908) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407344877742) (lf 1130531063778312272) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 15944596496403) (lf 5100601379) (lf 882806687940509752) (lf 15944596496403)) (node (lf 31339772796951) (lf 900814488306286632) (lf 31339772796951) (lf 31339772796951)) (node (lf 1098995421161226388) (lf 1130537656284774412) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140753999134952) (lf 17180983304) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 31337759285257) (lf 1144013269854871604) (lf 1153049061915164752) (lf 31337759285257)) (node (lf 1400987) (lf 7896017206044386557996) (lf 1400987) (lf 1400987)) (node (lf 761941) (lf 1044920335768289302) (lf 761941) (lf 761941)) (node (lf 3522845) (lf 129751902421006) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3342691) (lf 135250937036836) (lf 1089541)) (node (lf 57727112241189) (lf 783709901133512728) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575462789314) (lf 8265096207105371308084) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 1130517868027969592) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 89620666974236) (lf 8560036937906308562980) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 6715389547731715719196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449747471) (lf 828747552714588168) (lf 7449747471) (lf 7449747471)) (node (lf 16577896691) (lf 135250333057112) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283283) (lf 810742501865848876) (lf 1153051259327840312) (lf 117110136283283)) (node (lf 100617327796375) (lf 864790088797028392) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 936833944174329870) (lf 118211661586583) (lf 118211661586583)) (node (lf 210015244632126) (lf 9002758780282980319240) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1269907) (lf 1144014369366499382) (lf 1153055660864077932) (lf 1269907)) (node (lf 12953559213) (lf 7822320301741961707564) (lf 12953559213) (lf 12953559213)) (node (lf 193520556802128) (lf 16845930564) (lf 193520556802128) (lf 193520556802128)) (node (lf 3326247) (lf 82473304375316) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 130854232637496) (lf 11074117765)) (node (lf 57728185999369) (lf 6641611576436974796824) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852101) (lf 1144014369366573110) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241481) (lf 107762542116932) (lf 15638241481) (lf 15638241481))) (node (node (lf 11611119757) (lf 900805692213452828) (lf 1044925280483475492) (lf 11611119757)) (node (lf 16308953267) (lf 7084360458003596869660) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 1130537656016338952) (lf 6510223437) (lf 6510223437)) (node (lf 134705544077493) (lf 1108016360619688046) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7822230220957885309060) (lf 810743601377476654) (lf 1107993268392230980) (lf 7822230220957885309060)) (node (lf 35737953542169) (lf 963875879145439272) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332425) (lf 747682760227078164) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 891787498916200456) (lf 3195139) (lf 3195139))) (node (node (lf 157234323701774) (lf 1144019869408149568) (lf 157234323701774) (lf 157234323701774)) (node (lf 1040447) (lf 810743595539005486) (lf 1040447) (lf 1040447)) (node (lf 942147) (lf 16846340214) (lf 942147) (lf 942147)) (node (lf 3506497) (lf 135249863294996) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 129755660517446) (lf 9597689991)) (node (lf 59926403964941) (lf 7896026202248525037592) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035269) (lf 8265105220901695832128) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307833233580) (lf 138001997561926) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9530605704) (lf 1144021518205829148) (lf 8781478932684030279718) (lf 9530605704)) (node (lf 103916265447573) (lf 7822320292945868685340) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135158293) (lf 828747552983023628) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310421719) (lf 82472499068936) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782161559) (lf 878307492533633076) (lf 1071965570348023878) (lf 118209782161559)) (node (lf 516157) (lf 1144031961552699432) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 1130534358286712852) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 90169349013516) (lf 3326217) (lf 3326217))) (node (node (lf 88253503491431971867082756) (lf 117660831105100) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441922744) (lf 7896107279136445759534) (lf 140750441922744) (lf 140750441922744)) (node (lf 8929278100447367282850) (lf 1130534359360454692) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440973) (lf 10067050518) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 140747555405846) (lf 1335429)) (node (lf 100617059360903) (lf 1144037459110920259) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276696404162) (lf 7896071253637961613364) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547813) (lf 1071947981182058534) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490004103) (lf 83567984533528) (lf 17181769832) (lf 13490004103)) (node (lf 61026049777679) (lf 774704900767809564) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 1130480481410842632) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976913) (lf 1130534362313244752) (lf 7449976913) (lf 7449976913))) (node (node (lf 46731190542357) (lf 116559171977256) (lf 891813887195267128) (lf 46731190542357)) (node (lf 65424633258007) (lf 1008900880973791272) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106587207) (lf 698140415144149006) (lf 48934106587207) (lf 48934106587207)) (node (lf 140753864818872) (lf 8560027915313891016712) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 10330573028832560988180) (lf 900819985864613942) (lf 1153055658985029712) (lf 10330573028832560988180)) (node (lf 1548349) (lf 819749695282135084) (lf 1548349) (lf 1548349)) (node (lf 761885) (lf 1098963531296833558) (lf 761885) (lf 761885)) (node (lf 3473695) (lf 8560027918612425900046) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 11140792358) (lf 4630585349)) (node (lf 31338833174537) (lf 900803493189976088) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 7379562420672666271798) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 1130533261190987832) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 878296495806578716) (lf 1153012775078117412) (lf 7453250302387237781643)) (node (lf 385065) (lf 7822194192156302082076) (lf 385065) (lf 385065)) (node (lf 7449665551) (lf 891797947497889800) (lf 7449665551) (lf 7449665551)) (node (lf 9224480056519836713138) (lf 1130533264412213352) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516071190661) (lf 864785690750451747) (lf 8560181070686570725444) (lf 99516071190661)) (node (lf 9076653869361651925142) (lf 963869282075574312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 1044920335231418382) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445881521099734106334) (lf 828737104132898824) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 51129237020685) (lf 900825483422752832) (lf 51129237020685) (lf 51129237020685)) (node (lf 12684992669) (lf 954857684640301100) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 16846028880) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424565) (lf 675621313871790100) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 108864805060676) (lf 13221798021)) (node (lf 7181017131) (lf 8264925054926368129048) (lf 7181017131) (lf 7181017131)) (node (lf 48933166948361) (lf 900825483691229248) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 1062957274601717828) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154239499) (lf 954852741669879836) (lf 8707908128071660404772) (lf 3154239499)) (node (lf 31339638464533) (lf 9371756723147742019612) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 140754333794312) (lf 1728595) (lf 1728595)) (node (lf 69826975031351) (lf 1130538762775740532) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838675991) (lf 900815593925050414) (lf 1153049061109858372) (lf 5838675991)) (node (lf 11511056563710483300376) (lf 954873077803057192) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 12691792317210438565912) (lf 882790749048438804) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3293443) (lf 1153030365385375752) (lf 3293443) (lf 3293443))) (node (node (lf 157234323701774) (lf 109964249628744) (lf 157234323701774) (lf 157234323701774)) (node (lf 12819292335) (lf 7084369475098456277038) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 828752501791981604) (lf 1990885) (lf 1990885)) (node (lf 3195205) (lf 8707691946493453205524) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134610055) (lf 89620398538776) (lf 13959364688) (lf 10134610055)) (node (lf 59926403915789) (lf 7822284261949826400280) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747652) (lf 1144024264971223112) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906668716) (lf 1130533262130511942) (lf 15906668716) (lf 15906668716))) (node (node (lf 13959807112) (lf 95668450738216) (lf 1153030367398641702) (lf 13959807112)) (node (lf 134702591025301) (lf 954848888547278876) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 891797947766325260) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310192311) (lf 90169080578056) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963853893275631750) (lf 900827139937992756) (lf 1153049061244076102) (lf 963853893275631750)) (node (lf 1564861) (lf 7084333445201925619756) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 10403102742) (lf 1728715) (lf 1728715)) (node (lf 3244301) (lf 129751768203276) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414894044026257412) (lf 139646433067075) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 963865983540887598) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1130538757407031332) (lf 7047258181) (lf 7047258181)) (node (lf 3408207) (lf 135249997512726) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 101166076067876) (lf 1335431)) (node (lf 819750800901554310) (lf 6420169582758764707864) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1026937276495052932) (lf 7822320306140008218676) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449944167) (lf 1107976778201088038) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187370117) (lf 963859940656201752) (lf 17181802604) (lf 110511187370117)) (node (lf 131404458746023) (lf 900805692213231644) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344237589254090412032012) (lf 698140414741495816) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909393) (lf 140754334384208) (lf 909393) (lf 909393))) (node (node (lf 46731190509573) (lf 123151745310760) (lf 8781587028970692018232) (lf 46731190509573)) (node (lf 93696104703966975552176150) (lf 864786790262095912) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254295) (lf 747682759824424974) (lf 65426915254295) (lf 65426915254295)) (node (lf 208914994790492) (lf 1153011673687425032) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 101715094446217) (lf 954863187500105782) (lf 1071986461069115480) (lf 101715094446217)) (node (lf 532541) (lf 9371765739143089799212) (lf 532541) (lf 532541)) (node (lf 123160135106716) (lf 140747891458070) (lf 123160135106716) (lf 123160135106716)) (node (lf 3195173) (lf 891790797451083790) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 135251071254566) (lf 2483200005)) (node (lf 2751766537) (lf 1143997876691861528) (lf 2751766537) (lf 2751766537)) (node (lf 57729259987013) (lf 9371810780636921724982) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1107986673805738040) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217805837) (lf 810737553593761820) (lf 8781478931584518651940) (lf 42334217805837)) (node (lf 532525) (lf 6641611578635998052380) (lf 532525) (lf 532525)) (node (lf 1712209) (lf 85221278679048) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 1108013062084804712) (lf 7852564533) (lf 7852564533))) (node (node (lf 117108525670533) (lf 107213927055404) (lf 936856480538820676) (lf 117108525670533)) (node (lf 1515577) (lf 900819985864507432) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 1130534357884059662) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9408965512754617893054) (lf 1153022668803866632) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10478164998020038557708) (lf 107215269232704) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4362592303) (lf 7896161321232462676012) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668560) (lf 16846225512) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211577) (lf 107762072190996) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 129755526299716) (lf 2617319431)) (node (lf 15772000427) (lf 7379508360984463310872) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 9371846814931498893376) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 1098986071620747332) (lf 1941613) (lf 1941613))) (node (node (lf 385039) (lf 963856087936163868) (lf 1153052357497307172) (lf 385039)) (node (lf 93089501971846011145191444) (lf 9371765730346996776988) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 1130484879725854732) (lf 14430150867) (lf 14430150867)) (node (lf 16577880279) (lf 140754334695542) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691175943) (lf 1008901984982138926) (lf 1153055658179723332) (lf 3691175943)) (node (lf 106115288719513) (lf 116553870311464) (lf 106115288719513) (lf 106115288719513)) (node (lf 761931) (lf 936833944576983060) (lf 761931) (lf 761931)) (node (lf 3449251) (lf 1062924286098604040) (lf 3449251) (lf 3449251))) (node (node (lf 352291) (lf 1008916274136809507) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 8264961095818015064110) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 891802896575283236) (lf 1990887) (lf 1990887)) (node (lf 3342661) (lf 1062930883168370708) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355901063) (lf 810737553325326360) (lf 135253889826896) (lf 13355901063)) (node (lf 130303739076749) (lf 7822320290746845429784) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 8265105225299742343240) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8523735087) (lf 1130537660177088582) (lf 8523735087) (lf 8523735087))) (node (node (lf 10109185075051545919507) (lf 98960543219752) (lf 1071947978161979430) (lf 10109185075051545919507)) (node (lf 6936804533563976614036) (lf 8265096193911231774748) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319301) (lf 137998105247756) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896633) (lf 108860778528776) (lf 16577896633) (lf 16577896633))) (node (node (lf 963870385950048390) (lf 963869287243235380) (lf 1153055658313941062) (lf 963870385950048390)) (node (lf 2056381) (lf 7895990184446622285868) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 747682760361295894) (lf 1663131) (lf 1663131)) (node (lf 3162391) (lf 140746884317196) (lf 3162391) (lf 3162391))) (node (node (lf 810742502000967812) (lf 1008922875703066708) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663171) (lf 8265096203806836424750) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 882796796832153638) (lf 7315693605) (lf 7315693605)) (node (lf 3359063) (lf 738672808166719510) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p36134 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cde0ee863104254cd631c927ea6670a3c1085331851a0392997c3f50c5a146c214532d906e192a987c7a9261d4cae40e87aca65317cc3255327a55a20c2992c29104214ace1f9860109e2103a29fc3fd08ce4aca29ec53d0ade14fa359c0810d654c8e26f853aa6431abc30a85eea63f13cc20751dd87f6477298ec319261d4c6e316852508514c6697a8061106e4c5e047876d903a1db219dc07101450ce619c838106754a860ed92a0a61f07749875315851a1a42989c015002205d2988c01102ed4c3e3128069042510be1fe842ea61b01ec21943098dca1b9c0bc430586120de4182530b879e4c263969307a38a074a982c599260716842dc5229810248a2980c1350b3a14320bec17d1f7a0644824417d831e06547e2417982fa00740bc527d8dce49f297fcee71e160b7477b52fd83c6013c0ff52fb86a20d0c1a68a68a5f34be47e29049030a3fba97cd2f91f7a06347d752f98326061c7f352f78202051233bc5990b7119ce33b85d50ce54bd6311864aa5e7186410352f18a021602977c3d706654bb60808176a5d7174c2ea868ca5d3184490b41f383b600ec13b81f2a5cf04040a552e5820202bc01652b186ea4ac442a52e3825a4b6a113c643044d4b863a385bea5bf0f4c91e45c187f6166420f45bf8b8215942df47c790de0dd43e987c6a5bb21a43ddc84f0f754b6e2ce91b6a5b30cc438941cb835a072a420c7e310a6210296bc7330d154b560f3825d00594b4e1898212a5a30f4c1f352cf851a1a3a966c01f0bdd4b2e1fa806d08514b261638394a58f0df41c78280a58b079431f85eea5871a4c3b352c18c7e01cc11152bf811a1e7e3cf92bd90a61da295dc69310614ae604687e18fc221443b352b784b60a9295ace3d05ae35c23fec84f0ff94ace025841c8d6b17bc38d86b50b014ac643287c290af076c91181f68ebb215c3ae88210b591c7e2c4871e881b0fcc20652af8f3a4ab642887e0a5574aac81c8229204d4aae120823520394aa61898b3ea54f076c0f946b18e361ac2952c3f30bee114420652a38eee1e82358c6b10b014a8616b85f9007e07d23dec5f708aa192a3d4c3550f5221443de529f8202051a94ec7190b4a1bdc39d529b878e05540e952998796037c0ea5297875219ac3925295904620943e744a78b464a52250c4a10abe129a94ac7190e8a4a4e1ea873c829f16b427a81ba8293052400a814e87e3078c024861705ea08121f7c3f106ee0fba3a8c05508311d3e00787510e9d4a4632e8488886f01fc21b528f8b5e1cbc946d1c3103d1e0e4278782886f0ff429a8641086d4a2e1ed873ea513182c20b52878c1a1942942c5f903e54a0e5178685147d49fe0f2927ea50307943228222a4ff0ca4112527d87b21ce293dc1e50c72088a93cc2cf072949de3668712a4eb0b1c19a47bfa4ce1efa405c02302ed1d563aa880b0ab149ce080817a8e7f1c6439f47c190721f0210fc1e5043d49c61fd81e300ae00b2937c4e90ab1486e2329260800b0014000921a8ef7214c3bd526d9a7e34f42c0526ba4ce20ca934c61900ae106a3eec81d0fb9486e091921b0ab1499e429879ea4cb0d04518526388d2498631b9258a4bf13cc53f525d82060e523d3c05305fa052a3adc75b0f4d02de0d880b6a4b720e4405443187fa10c292cc3fd0865495e31e924b8c8a0a9a920c1e524811ace1fe924a85d70bac30b86b30da11d963cd85af0eca209a92ac37b0555490611286390c8a11ea3c8d2410f21494e33c82aaa4a312ec3cbc7610f2d476601181748ff347643fc524f8cae1a2a926d22d10a9492e3228432a493190c112524783ca089a922c10102e9490e1db81c88feb1fd4920c865103d48fe09f812d005904e60948139005948f612d82aa839316740e4523b8c8248e61fe8436a46f200c2d7523587fa191421b523383ca1914113523187620fb2423c7d90eef211c3bb522f86d628fa912c1ad244948b643287f48efb20e43be521ba4361dea915c8530fad48a632282248fff21943ff52278f0e20823b0c7610ff1200e8e988208ebf1d7c40152258762072a911c7dd103a1e92910c3af23f9487e2ac921d8fae486e42988088e731c6439c52198fae214c41952178cae19ba90ac7b7109e216a909c63b0d15484684786992121483e12d82a6a41b177c2f2868aa417174c2ea868aa4131d8c42f48638172197c8fe483b90c6219441d483d8ec220f28f7c3a723dd481e8e188548e5719f43955205875e0f9a901c365237948060f381e9072947fe1e1867d23f747ec1f151fd84b60a1a8fdc78d0e5d47e63d488510fa947de8f383e28f631f343c3c8590f0d1d363a687b104b147d61ff84010b0147ce08686b90a1947c61fe863d00fe10ca8f7c5970cce1c928f6c2c723d7096c1d98394a3d3165c0dd51e7a3a61f328f2c3b5026646da8f1c1cb038e0ed40a551e18b2e1c8a8efc13b0355477630a841ca3b71e74349c8510f511a4634885dd0d251f463b287d090531d3441485d0a3b320fc43551d7820200b28eac4df0a19474e42c8856a3a31f2c8e7c8650f21473633e91cb879e472639791c783aa47164368799904a1e628e1c86510c5470605c8286a37f0de419a51bd875a0f9a8ddc3b305051e3643188650f951d8e3b1878ca373132c2d741c9835a04d40e451b7835a07228dac58b073a06ea8d9c3c103a5) (ReplayFast.packedGroup 6 0x992865c7010b7d3ff68658ffca78f08c49ac53758d9a1422869c633267d211e2fe80a7007a09d4060884708193e5e2b7850a9f073e0c9e390d31f2e11b4810502b87b20e527cbcf971f053e663c391b49f2f4dd403a902320563e5c34d93d71f314d76034935ca05701d481184af247218f481553d985ee14229ebc63d24714f562cc850aa7a717dc32553d190624bd29e7c5f704254f3691588330f794f2e097810aa79317d432552a5807a4a929e3c4ad20454f16300840e9887055c0aa8c42a78728dc0ab8b58a7830a3c10853bf8f82003a9dec04b2777182c20d53b7876246da869d3b71f05400629290d29fff3ffc28d900090b3216485d82352155432e28e851f21954ee620d84190c2a14329dbd3b526eb4dd481151dd8a0e47729dac0750861212603a8848a76718e432853b19bbe37842c053af8eae1eb29d6c49508194eae3038650a7330194147862504214366353869f21b146fe8df83e8a54b1254952537d8e2e1abc38a5375895a40829b6c61108354d7e1eb8334a6a718cc328874124154cce062802ca6431d1c1f7531b8e8216fa98cc30b0df14a162cd81c6a3c712b42558f9890cb15bc2864859849608c485748538c7e088a428c77d001d213e38383ee886b191421a48498c6e10d241fc18726bd053e2c5814e901f061c407483980de4962417c44d263120b60d691e28127189404947a980be1ea2412c44926e9208e02d937c903b017c99945c780d2171a40dc3fb264120660369352902f0fd498d481580da4db2409c1db250907c60ed81f083ef076c0fb41ef83b607ba0fac1db03e9102e1f9840a88230fcc208421583ba0852107c1dd041d10a61fa84288423077410847d388aa4e6207fc7d301fd02b63e980ac8f371f4c3cd478f8fa61e3a3b8c8250ee11fce41288228f9320943f947598f921d623b7c7c90edd1d5e40e87568fcf20743f347f1907e1fc23dbc84f0f6d1d4e42c875286eb21641ba47ed90b21fb23bcc8650ef11ee643287b8902320e4424425990a609623bac8530ee91d2e428874a8ba320bc2e847fb905a17422b1c81b0ac51f1640a85628f67205c2b147799022158a3b8c8190ac51d4e409856289bb1fec26e43758f8a0dd212cc7b304b103fe3bc80fe815b1dc4056400f8ea6003a3a5c74b001d1d5e3ab800e8eb31d6400753a98bca19ba9b3c1ad26cd4e9e31e842ea66f01b499b534788964d1a986c3fd26194bce0f192f283e717fc0f9529187fe4a42950c24525411d461fd8750a74b0f4c90252938e324a4a944c3fb251149fe03e927ea74718e4943410b835e042a35bc71b0d6d09960f382648e6f1c6439b473b8e321cea39ec7190e79088e0f2822284430794110448987fe12220e2c1ad0389071e0d681c6839b06b40e6420783c6081a102c1e3040908060f182008407078c101441987f6106220fc3fb083d10d61fe843485a307a416844e78802139a0ffc1e303fd47861d591e088370fec20d441787f6105a924c07d249114d63208534a66b01f499a529d87b24a72919c081246549a61fd9268a7430e241c18334a71700b42f08222a433137c29b428b88aa4862109c62503ba4e2c1094285850a0dec145539f821a06929cec46724b14876959921d0ab94c7e22a931ea737190492c539980824c7a9cbc075258318f492c51ed8c224d6a14fc3d723d9089603981e5258218fc14d829f04494e5631f868aa7270b4c0a5539180e64d0a3d7c7c90f5d4d7611c935ca71f159c29b4225844a0c961928394a71b1694945521980821ef490c931e812708e4049938ba576192a924c1e5066249229c4c1e50656190c110534383ca4d0a9c3c2d302454c7e1f985f7263d4dfe1fa937ea5e3020491a45058a0a4bc29c2c60f0cd9103e1f9840ea7070774109535d83ba18949ae422780fa07941988226a4530794914538180660644047537f8a3a10a2992c1dd264948a61949228a6fb1894999537b80f648e29bac5f525e94d0e3219342a5af195c96b534f8cb21602426c6570cd9211695e808e9057067c9ba4781a5860222298c531269d195631b843924b114d61fe807f0a6a10d2313c63708670ff403a84328017189c32a86db108a213442987c910561e042e8800b02c94de631986508f5308dc18987a901254dde01180e4a6eb011c05153738b4616f23e1c8650f860dd29b8c0fd030e13cc0208122a66707741199332a6df181c90b536d86224cda2e2c3f303261712425c3fd0c6e11b4219480d83ca48a23ebc6ed0671144e0cc80a28a1f143c2b385128b8b13cc020855910122034429881d0fae212c20785c50db54d660369358a6d70ebc140480f81fa13cc0b285590f021f2440753698dda14f220ec3fb08394d9e2ce81c6a6cb175434753638aee15c429b536187120a929afc04109e603f420781650faa1dfe428877e8b8f171c2e1935d8622084a9adc3fb00a2106a9acd32f2656024e0ee8092a6af0bdc0a453558bc2178c016535387ea0c6498d933726574cac3f3535187fa181c028846508354d3e2968580a69b05bc0d4534b8cae1a2c9a4c6dd0bdd4d1e030932ea68b214c41585d0a5a70794112484390a2210a049c62f25a50246048800101254d0e1958224a6830fcc01b840ea67f195c3475273833649ca99ec7870f254cee1318394a57b4af43eb41c18382053299cc0372565)) (q (ReplayFast.packedGroup 6 0x217caaa55a5aa861c92ac4c6f72b11568e09a850aab431634a25559fa7420a9aacec4eb0ef1566e2d1874107b61cf2accc59b23c91e363c6954aab1b0f543a2958cab2f0f4c15355958c860882ac9c3d507cd5646272810aaad30dacab4557b879e1b5cabd558f8b361d14ac2558d875a0d941f5555faabe216aac5c67f2b0d56260b78336ab0f0f3c39755858b4616ea949c5a52525560e09981c4aa1f0434a87558187a6480a0dfc3a7037e1b043c788612acd55fe2c98724aafb0ca403e9244aaf7058c3989579a38a075a9b9c74526e5494e06a9252aa930f3caa4557786ce0faaabac07d043d55ce373873aaae31664a6d52db87624b6aab7d1ef2adb21548e1956b87925482ab4c3b107d5559e33585930e4d55962d187410b75558e2c99296aac3120425145bd8b4216f2aa4c7252a922152aafc7fd09f9557610b92eeaab71ae48f0555987861cb29f2c3d127c9555e1b59320aaab0e943608722aaa70edc06781c5024a04c404a92d52a39554642a954fa386552aaa3c0cd2a8d553612d83db0555552e1e79520aa93470ca905547818e00b2aa2c6110839550e3b8885eaa830b14a9a47218cca1c82a9fc665090254f6392953b8f921272a9cc6d7063a4b7696e872caa6f120424e55358d820b8aa99c13b0a1920ee41d86a8aa63199424e42e3874a0b8c391552f8f761e52a96c615083554ae2cd91b6aa5301e4155551f876e547aa93c5a30b715496270810aaa47085c07182a4aa4319f4397551f8b365322a8ec0cf038a0a1c14081312a31546e14095198c260812a8bc3ab0b2e197c392551582660c0aa89c3af29c9544626f8538aa1f1ae418144bd890212f2a86c10d0609542e09d8302a983175ca60550986d60fbaa83c85f0fe616a2a68c0f501f20a0403794d0aa0b037c0eb550387aa54063a183eca9ff0f441b083e6a9fb0f441b083eaa38f0f3c8e3872ca9f7190421747f98ff212e2a7cc48129ed485608a81ba85c7485417154f78e5e1fe425e54f5860e53ce1c48282a9e30e0c14154ef87aa1d141f654eb8e8e53aaa76c141236d53ae1b383eea9d31dc443654e78ffa13e28a7c4050a8a453aa72c3d307d9538e1e982aaa9c31b5c39654df8e8e5362a6ec56f0a11536e2d085ba837f0e842c680bf024206faa6cc5990b75535e9059378a9ab18e411054d38fe21e2aa68c0490145533e32084328f931f2442f54cd89121602a65c85d0fe2128aa64c0cf0395531e14094c584be19b2a61c05526d953062f2866ca37b0f441ac91bca97f014c0ff54bd86c24c82a5dc1510da60cdaa5cc60d040152de2cd9224a96b166c0e554b380fe10c2a58c3d106be0faaa57c05f089618c404787e1085152b63029424a957066497654a9847a526a90fc19309e6010490f840ea94f1834a52c0490405528e424846d02de028a424c46d10911efea1d82d90f7d528602d8088a93f063ca11949d8f3e0242a4dc0432876488c9595499809a05340d681c30b01475e03b91d6a92f041401654958c620842a49d2bf28490b4608182d0a7d301e49f4549182c64cda9bbc28d00ee4ddc0bf548f815e0392a46c1050289522e01a92bf28c9522615080e4a90f168c39d548580f64b02a41c633250d211601b8195108a4aca9e2c4f72789520628a817e8f671d843d9485380f2214aa3fc6250c9551f6053820f28f7056c3a754798ece1a4c41152cfa59e0842a3bc03308ae501aa3ac04f040507be16b81eea8b31864a2c5473847e180c16e808928e31e7c0fa544780a6511a9c9c605272551be0088204838301340e0546d84460a7c969546b80a6185c17e8204a8d32004293546780a21062299c533247151962fc9424a8c7186402b841ea8c302cc948545f806e023aa2ec03128b7016c046545980ae1072996c76d2659515e0ca8090a8ab118c9ad54538c0a501aa28c60b08de4d6aa27c0572801477602a91dca89b103c206858d09b2512e25187f10f6551263019424a85b182ca1653258c564c92a23c60d288b0bcc10254438102486aa20c62b103950ee16c943aa87f01fc930543d8c0a1032a1ac637286950ee30181f4a75b18149d65439858e0cda3dfc7bf06a950de04692c3042150d6234930ca86718e41ae8220a86318dc328542f80fa5002a16c465083509ee176827aa85701cc05154298e961dcc0605427892a2d52a12c03b04e24a9aa11c04105ae07d29c1c06906224e0aa10c7fd0f89507e30b8204a817010c21f940b03e9507616383d7066d506e2b2853aa833174c92c5417876647f2a0ac1690215504e038819d0145504602480732801503e3068202a81b08d49e092bb0f79502e933883325e950262b785b88eb7010c302940705ae1f7c3ad81f4a80f13cc20754058d9a143aa01c2d725421efc1ab427b84f607faa00c6390c1a4ffe9698223040a0a7c10153fd8c3208129fdc3af07ce4fe61c182868f8f1f1c39853f78c32080a9fac18727e74dfc28e87558eaa1f929f8c04903fd4dc602083f301fa21449b853ef80ea212a9f6c33f06720c445a153938086103c0fa84e927254fae312823b04214fa615090018c7e491a429c2a110a53ffe7ff851d20014dfe035937ea7cf1aac95986db10221f6a9f2c35f07cd4f8e1e883e8a7c316b43a9882084c7098c2f753df8c1e1c5a9eec10b00594f6e283841e84cb177433640b18162) (q (ReplayFast.packedGroup 6 0x192c1458833193648ac933840f256652b42748ccd194e0bdc029814c8c3f17dc0d781ad0496187c325828b106620dc91592670eda515c64a8c9b007a52b420792b3194e13a4666805305fa053230fc24b0c3a187c3108ed50ed23b2ca2b8ed29dab48ac73e4ecba8ae332273ec6250c46188430f861d1cfa3b2c6648ed399a24b5c66a4ecba6723b4c7658ed525ae3b62769c60f1da621347674ed38c1e1abc37d8ed31c463a1632b92c49cfb0ff465b8e811d0a4ce437d8e7cabb30fec1fe847aa7b306bc0d6856d0af6051c9ec8144abab062c04855d18c42192aae7c1f905014d56030824326a9527611b9355832a023a759c1af03624d5273ac6dd1cea1ada748c313165937e63cf80889a1b52740f94cc5880610e46fc892b90ae1032001c0031b8107ae02e81830111000e495837d071e0a1c66280031a1a02742bd856d0096011c28581eb04ea3acc24d8bb72b9e358c74892c11ab5573e2798db89d67012c6d64e99814e0302748c43d175934360018ca28eeb36c421f8dbc83d732540258049008e573c3518d0103d61c1c68941eb99ba339c679837d0ada0e2c2bd8d0d060e1444748400399ca000c05dc6a31b79000e13a8cc5125600bc1be838f050e06b41c5877503d6076c2ff823f284a1e743d2876d2ba23acc00183f500c2524c0448441088e392c74c8055060e357c16e8aad171602ec087874a80075744042802f000610e407994852ba9000e11f85ff284a1e943b687a10eee09d4a49945d0006030424b95db1a5e39a423294849d671dd411f85ff284a1e943b68cc5125600bc0d892631d66524ca2e806100be34aca448e029d67574411f85ff284a1e943b6802f2baa0184220844b0112393c02a8d631d66063c3868e30abab0df413a838f050e39f40f5837d0ada0e2c2bd8e6d08ae391c02a83071ab6143416e84f51719574611f85ff284a1e943b687a10eee09d401786650182000c0539493011210e4383870b1d66112c0ca8e29290a348aae5d5cb1cd2117473655cb888e112c7444e678e0e399a6fcc1ad156a15b42bd81210a162eda6fac70d1bf1341620692bd01191dd63ba8275010a0df41c782871a0a57447094d0584ea24ac1be838f050e06bc2b6857b036249c4029860d297237d468295cb0a22384c1198dff1a9e386c24d84f7176d384e3328b109a0b09d46fd8e25046634126fac27506fa0e2c19f82491c251dd613a8cc512560df41c78287035e0e2c0d88df5067e09243ba927100a652e4709c30316221c1c24d8e668eeb18cc96988531a3a029c3ba4de9836252223bac24904ea00bc1858de90ed21dac3ba87c10182126c6ed80551a96384c1aa82db1d8b37e43838df09beb3314319827506fa0e3c14381af0362214c9698df524e252e49d1835d0872348c71288478936211a6fac63325a60df41c782870aea15ec6eb9335268635ec6fa8de30a76147c0c5836314913a4627b82dd1719395e19493129c2706bc0c0818f0306375c6bd832902e937a67098de90121384eae7802f0afe15d42b6857b087237a4a5080891a3a018402e93b11af650d421a816f2046125c5234de9832a378a69dc05f2649341624d8b10998b1a646e2492b86fa0e3c14395e31a760df41c78287035e0e140d895cf2bba24ac15582a703ca00b46628d050d323422682c49b2bdd33161fd8d051bd2395c24a8e9101d6575411f8cc49257573c0d781b11256576476282911c264e2e0f2938aabb324ac0d880e5035e06c4af681e5005a0fecaec55ef87f61a6472d55cfabde573c68255ef84e209d46f455edabda0a4c1478e16abdb15fc2ba856d0af6347c148926cabd706c407255e59bfe0a3c69355e3835e06c4af24d3b9a760df41c78287035e06c4af1827304ea579467355e9836203941469436abcf4b0c04655e58406078c2ec802cabc70df41c782871a761994aee55e1873a577e1e083e2abbb06bc0d8893d127e00b2aedd5db092e124c67955db99f6126c72555d9927e037c693849b19b1575e99884732ba35744114823f195557466e98233194d4cc69988241046a374a998cde70452383a75ac6e50a6d34ee1be838f050e3ad40d781b11a0a384c69d802d03c637a4138822911e139d6383873a9a770df41c782871d6a384c68281b107f60ff472b8e75007a18c403693311bd209c43028229254e34ec3ce53318bb2080a69dc693278208449988d3a9d6b06bc0d881e5005a1764ae88d051d6a080c6f455d380c2188c2fb932d01193ad61fd8e570bb218fc138893f092a3a44ae98eb52baa08fc32884751989575613888f2aba7090447955d1aba209cc332893eaba317641fd95d104ea24fc24d82031bb557461018ce6925706bc0d8892b125200b2ae7c27319cd57360ab81d08eab146c3aa932eab970bd410055c3817e06f2a69c4c30b0e02fc0de94d32b855726308860f0a11571e2c491f70e4957160f381e5054950162c592148287050ca0255c38b0e5582ae0c47f08f218dc91c55bf8ec22012adec5770ae214eaaddc1d52b731e442d655b78cb21222adac59b0b75553eaa787eaab6713642a384fcaaf30f3cabc55b1812a06aaad7c1330609158678c90d7047642c2245c561091613eaad6c3db055b1b942d2873a85530ab41c182a8ab5704d49b35583876a560a94bc5872a0e4a5aad4c4810ef213b425255a78ee2) (ReplayFast.packedGroup 6 0x15fc2ba856d0af649845fe95f384524ec2aeec09d164152261c2838f054a478c9388db505ee33dc6758cd919ce08a414783fd035e06c4a3288f70059519604e8b2109822c8a8f1cdb52c0651941c2838f2c060a94af9837d24e20a046da82f723c65814a4484952bba581c138809d17595776b0495dcac0b0e141c782a523c606bc0d8804b1d6600b42f496050d1e57b2b04c2712c0f12b468e560592ae575c47b51e3835e06c421d948900963acc01685e90d1e57b4494827123c5580e1be838f24e20a046da82f719ca576cb009605284e111421d8e52a84f4cc4b01809d284e36b2b01d3312c055816998804b2c0736841388ed8ac03000c32b837d071e49c4140932cabb70e3c1c295daabff1a9c68055f386fa0e3c9388281000657c62ec85e70ce157ae1388ddaa91312b46935465895a3362938cdb505ee33940d881af03c6012401692711b5a15b42bd84951226369411a82311b7a36a4a23850b1b72351c27989eaa7cf0ff46d84ed9835e06c447888f300593b3e345870d0e75372616c8b08999b333467b4cd18c0e2132666c4ab1a1133262558e5a997f37b471c94471ad932de0f28c9a996732cc72784531d1132ce22b845d1c9532ae14086729937181c1c5857b0cae17bc38587050d6d0bde17b80f89933023496193248f03017c3c09324992b02440c88e0a97fb381c6ff8dd3092a09c45d645c588ae3a8217bc2f71b7a3b64001838f06fa181ca3282811b9232545fe95f3196e332431481b1035e49c4659803d071e0e1425b8cbf193257ac15392d3061617147678cd08b8b194421c851b27ce3334385946b195e171464d4bfd999206c40d79271071e0e1431c86370c6a3acc65582a700a60a4464d8cd1196e32cc2ba856d0af632fc29b850b09e6146c5fe4dc99b920e3c76c8385055606c40d7837d28ca0a0493892410afe15d42b6857b2be2187431c86370c6a57b4afd873f04665224595867d24d957c6af88dc9071e3b641c282ab036206bc1be9465050249c492081e30006181c0d6856d0af657cc11195ed2bfe00b40fc80530a1657ec119805f15322c6c0468b250ece04843498d6d28823452affd5ed11f257f611995fb9c2e380cafcc4b71a3d57de1f195f5a52a46e2af9c4690ca157c60d881af06fa0e3ca32828124e2000c30384392862386a6e4c37d071e51941408ed9070a372421c93a32bb70a9caf55241806200dc6794dc9a86a06c40d7837d071e519414092711db236b46d8803700c24904af887e30fd248ac3b7808d049236a438594472bb63722af8cdc5286a36c431481af0c3e14540bb8d770a3a36e2920d4351b6201840d881af24e236b401b838f070a060404587692456039415393a3248236e41b19339035651ac6e455ef89e61d52aedd3c52672358aaeac23f0492375aa44c05b103a1eb43b692631c360232a32c67300054a8e95180c0a7d30aac11152f786ba0c0a76cc0030cae3b6499692f6a6af00d40188ce6a65b181c33752f785ee36f295cc06125724d1a935c5150c3d492e319868a9db3000c1be838f1dab0a04309884c9d9f1c0466a4e1b9c36110422b8e6c9c37391c2258e4e85ef000c1c781af06fa06c417b8e1b1d9e49c414092e89d9f10e49608ecf1da7118422c8e4e9d9f32dc21f8cb29c370bdc70d84611c7d3b2e34e8e5a9cfb0e3c1c281b101ca492c98646ef896e349a17bc6ef05ee38fe34e8ea69b2f016c6994d458d3a39e2377c00305ee351471f8e7d0dde06c40d792711c9e17dc0f1824d0c8e39b41fe863d258200b496b8d9700a63abc7188d630c42063c99680908ddf195c30981e30aea0e1473683fd0c7a17bc91c868b0dde1cea73ec2f71c7e06c40d792711c9e351417b8cfd049a00c4ae94e43a572187a71fc2f719fa351417b8de3049a522c34e805f00b63a9c7058de91a65386e34e8cc89a8b0bdc65f4cbb8c764b5a21bc24128c90bde0d781b105ee10dc64a8cb324e2329c12094650d3a499c6648833036206bc9388ca7048217e497a86a7196e351465d4437886e36b26cbc0030c26078c32b838b0af6576423d863d0bde4b5c38486b6886f0934001838f035e0df40d681b124e20a0421b8ce70bf200d46cb8833106e499c3b681f501220b4c0c0818b0322338466e8d9f80aa4bda6cbc1b1035e49c467385f90d3a4bd43538d0919ee33ec6a2c463258110de308824d1b2e351421b4d97836206bc93886110d3a485c6f64d458bf2519493595d0886f0934a32948b0d3a1e94030805f0eda19c421b86571cf10bde17b8002993f327c31f863b1c3d327e76786431c2d10de21b863d0c823b3a30fc06108510bde64f824d05ee1da43b6922b106e39f43de42f7993e093430f85f705ee48ac419869d0f7a574497a861d0c4a351421b8cf71cf23a04701945d06564fa46954437836210dc70f8ecf1a225224a2e8d40886f10dc6cb92d72baa36526cbd5d51b3d351671c8e3f25ae390a17bc24d006e17dc3e9840f256613a46d48091011a060417b805f035a386c9ab8d4e85ef06b4048808d0302062c0308d452afa052417b8d969a8b356c9148d44993f187c64a8caf007a3b2c1208235194e32ac64f87d32566326ca358ccc993f4d0c66886210aea15ec3ea92ad0d3a332431f927f193e14ec9bf9239196d3b2e76586210c4a33449a18caa9d9700f42fb81af035a)))) (q (q (ReplayFast.packedGroup 6 0x88415586570bde1b1c35b4caf846637ea407c04f101d329e1968d47194e0cb411e8cd5195d351e11f8df52ba935061c78385271254a49a14cd58e1a335241cc61107f6378c23081e50afe06bc2ba856d0af606c402a9611005a4ec403e86231af6062c28e937f0fca496c937841e901f184c13f82028eeb4c7caf284b71d290cb63ba8da500e60cb400195e323c51dd619682311b510cb62ba857b065a06040cf819d107235040f293432bba14ec86c880f086a1dd46bb8db11b72351c6d68dcd00d657ba407c1e52bba06740cf81af036210e404f8eb3005a4b4c1fe830b1aee36c46a3806b1b5a36e428e880ea1b318e41b192d29b8b039c0014d4190720cb486c80a101363acc9d54839865a0674037807300ea43642ba857b0a720e3c1c2838b19361c14157833d107257ec6a08d2b1d0239e473682970632147c5ee4d41870a15d439f8dc5096e34cc6a0851d06322f743428c529073345caeb8d84865b20e4196806f00e601d40388d7f1a2e361411a9616865b20e40d78003008a028c75995e3266235dc0bb8175065a5342998d33124fe35ec1208d8eabc709fcaf156179b1e326caebc4b71b2953462ba857b08da14da41cc839286300440228002a7b315d42b685b89d9f181ca184e8d895a3462546c1af0362179c2f4802c9073534454695d7107201bc039807502a215d42bd8ece9073575ca688a8d02a215d42bd80a31072039c746933108da3b3e29c93d92c2e08a47c14e8d9d6605441c781af0aea0e142bd81b103ca4d0c111802d05560ff42f385411f0609047678e8cabaf5344546961d014657740f295d6ac3b05442ba857b00de01cc03a933119361c142a08f830452381caf28d1ea9a32a3430994d10405586e31d868ea9a309fc0018097071e0df4a684a8d81da000c04b80732c36184c10282f31519586e96390d92c33181c32893718bba19ba546c0ed000601d403980eb198a15b42bd861307e20814288800300b205442ba857b0a72585c0ee8db905a62a346958e471ab633dc0539370951b351c5468dacac2f15ec2b6850b0aea054429c8e0b1c0637fc6a78a8d8a3a13cc0c38a8cac270a34b095615832220bab09c69304215836b068766a94308cc147818906225284961820eac2306bc0d881e5010200b295fc60500864afc953560f845a0232b06c1dd0d26084410785c902b61d2ab05c01101c9582603c80e4ac0f3a549928e06ac0b39e4b01cd951c2e02fc75356018b2e0eac39255ff8466388aaf9d2992be347441f155ebabca4c7a940c081250157962579465895a39e298fc57f0aea15b42bd8d2f24da12ac6954e8d9a6e579474650d99b7a08d46d24ed9846609347074dfb849237ea64dc01f004218cc64d4e2d86322f72428c8510245359e31e933e85ef126c74c40bf83161474a57400380060bdc41c8cc5017d339e02186051ace52b266ccded096e3472662c611009611c420d40bf998a20e417b838f06fa38b40f181e505024cc447880bf04e203ac0f28ceb070a571466c828f11ed02fe0d688af03c6339c05f89109c5b0bdc76c8047005e38b486c8ce51b5a351c21b87a50fba4c7c6dc50d98092368276cc1b1035e00b476c80028eeb1dd46d64ed98bce17643364e2d9b7a331641c82f700060e3c1be8575070a181c23a86510c6618e431a8eb3054e1cfc02480eb050257b46628b2b160e19f468482711bd933161c78385054e0af45c1867d1bda08a470b495b96420af45bc4839800620e4662895b19a23a324adc2f712b60794aee8cc51c9620e431f8003035e06c432392d31db2184c0248205005a0ff4734843f21b2092c1ae8e2ca1b30ff423b890c9db333144ad883905ee0794aee8e4b0006195c2b6838f06fa15ec14094652046090476c8b11008e027458784050ce22c4c30785109acf488c2064cc58d4e000c4ad82f703ca577441c8cd110a643641c781af06fa06c47298495007a57ac1fe802d0092011c1408de71ace09c43028cc5175a113c75055eb9a6e57962568e70a1b320e400186570d4e3404666c6070cd9332634e8d08907320e46648e950d3a3a32664c2f712b607940d781b11992012401683fd2549332617b895b107243640f295dd00060e3c1be82812bca3324322809d24b133266668cc9092a02745d6843b08a239c2664ccc91c8d57960d781b12be200b286cc2672bc64364a3255e38092578aa44cd0104e2379a86cd5ff04e24362a32ccfb04e2408a679d5eb19e5509e376833690730e3c1c2895b0c720bdc11182ab10724a966da8db124e312ac6e251e39b4208f46d4483988da20e24adc95b2bb6256c8f182f724e236c42339484a4e30bdc6da927106fa0e3c140960119ca36b46de8451284d256e1be838f24e20a046da82f700060e14152948912b657b4869933117fa09c4a3284370f4a1f74af992a52bc957ce0258ed8a8cb34dc1478e0e97fb374c1478d1c92b752241c2838f054a0df49388281035a2ff449488b9017e256a9f3cdd326624e646f34bfd9b6a52241c2838f054a478c1be927105020bdc0d781b12bba2ff49f38439005a51949988b0704e2376c2288de6a8cb15fc2ba856d0af6519493095f2abbb06bc0d883fb009600b25fed489070a0e3c15291e306fa49c414082f70afe06bc2ba856d0af606c49f3802d2bba4cc45fe846d2be757cc7014bfda662) (ReplayFast.packedGroup 6 0x378c75392bf04ce4dba357c04f1b8218146688dec8cab32cc02f832d1b82355c6ed8e4f0caa4e043c094730ece396c72f86930cae17bc3578e630c5e2074af48d268b8b141c00892630b89208e0c8925e8b8b141c0088003009e17144118051005e0cb441c8bfd1992064404887692456499c6708e2528a6375a670c01100060144027802f19c2376c9e28ec499c30cb464a943b1cce397a664ce4f1bc638c465bc605293d3256302942297fb15ec0088637003237042ba8bfc9073141c00880030b8a208c6e0804d0c6e00642ba857b1ac620e46a98bfda66a32dc6a0853b246920e60088003009e01346a580511aae18146af802f0a0e0cb46e0819501221da493392a704ce4dbc0088003009a1a7c6b648238b8a0044001804f009a0144017832d1bfe353c6e98605192a1da491594071c15205e31b8469275519560c88e4e8b8b004432a85079b82205c283843923da3b4c28388171b8210e48f685c48a0f36f440b8dc1035a06c428386a7104600bc01b80351072034c6708cf290471a9c28388171b822ff44118cc91a5e208c6e083fd065a58446f48051009a013c6938d571bb6016c727808d03221da4a39926719ca397a664c8170a0e2ff41fe8cc92c2201447654ce18c225152411cdc1065a004402c808100f6208c691808d1bfe51e46934bfd8a0e205c1968dc1071e06b41c281b119c23454008805900f60a946b380d304ce09fc04692bf17fa3472411c8231c0d345667086a70a0e205c6e08d151a5f3514703805f1a5d35161c783851ace03a41524d2f8c4a3512411cd2f2bce208a6a2c32d1b820e3c1c28d672bd20a9268acce119931a9c40b832d1a2a57b4664805b011a34763b3869327d636a268ac0d51991338640b850707fa5844027804d01020cb46e08ce11a961a746b68de91a2a016c95f8d1384ce19ca670c32d0a0e0ff4b088817009e1a9c67087692456499c9e287d31c7e0cb46e08de31d563396409860f04ce485a670c081011a024402d81911b2e37a4664c69d0afe15d42b6857b24da03a474a4caf80be369241cc80f1bb5141e40b80851b823324672802f006e00d40198ce10a0e12fc0d681b101a609fc6ed847d23d9141e1968dc1035a06c465780d304fe376c6a58611083e141c6f188391be24f9c95d882499cb1a9c6898d1d065a0184046876924ce48ac6e08657017206b40d880d304ce09fc4098ce51bb618443364d1d865a37040d681b11cd203a40698d2b04ce09fc02d8ddf011a1e7c4094d139b82195c066804f009a014405c832d1a261da4046809100c2017c02e81811c8e356c6ef8e031b0a17dca4f8e571c51344e1968dc124ce344c6ab8ddb0bf207d433882dd0c1e397a689d22b19ca356c3e98e6c99cb0cb40308623011a1d9c9568d1d0851332640b8ce51a8a0cb46e081ad03620184311808d0ed21d9c9159267255a10a434e8d131992204c69bc26701a534762fb86a71a021032689c0b900a2013c72d8ded0bee50f43538d0189025132657c1ad036232bc06980e919e709fc8114ce59b8200bc01a869d199133862bf81ad0aea15b42bd81b110324ec2664c1ad036220646f64caf835a06c468e881984fe034a40bc00319ca01e440b8da9065a000c6728079102e3704657881919c233cc0188cc899e7000c02c832d011a1d9c34993eb0d02000c196807900ee5812670c00300b234047078eb90062326240bccaf1b82205c40ccd3719e6379c738481799ca370432b800300ee01e46578059065a206440b8cf71c063614018808d0ece1a4c9f5931d051a586c7404817865a000c02c8caf19ca01e403b8dc10cae206440b8ce10c76327e96b8d12902f370432b832d006202343b38693255a205c6bf93eb051a586c6cd92b91b15205e3118dc10cae205c9bf8c9f27d60a34b0d8eae993f19e46e08c9f1c3e4b5c71148199ce234047078d8f006218c440c808d1d7e1d9cb09961a99c334046708ceb1a22113440c4de7887211649348e469a7b18c440e4d37a58e33cc73884591c8e4ba46a24cf3889a112c7504ce5810a03ba657c003010a01ec0798003010232bc1c2807b071e0a9402c8011065a37046b38d2319ca383c6e98ceb19e637fa691c46326d93396001805919ca3ae46f68d091cb633ce22c948a99cb4d5c963800300b24c943d6876d011a339414b8b0719e61164a444caf870a000c03d838f01020a946e08d67065a348c6578d3d0d3a34da657ccaf0ece1a4c6d4882328823ae26d4ce0f0d3a385a6bdc46324d1348e21c92691da617162e28e5299cb34dc22c8d2699ab34bc6c38cfb1c0e32bc01880a7051e5832657d45d19c9329e91b87249937381c1478d2e865b370464d832d1db2329c40780030102326c1968ca7101e000c76c8079049a34dc7388613096e213475c4ca7849a08fc6f3432d865a328a64dc607194e078c40780030042326c31a934b065a328c66a8caf049238e2657c32d194e203c6518cd5000632bc0408d7b00f212dc6914d7b849238a2691c2491a4533563828c9b99aa0cb4653880f1946000c03e807f00ee32bc64d95fc9a8f0d741b4817899ab33541968ca30c7232bc38695fe99ab329c40780030022181c102832d194633543868c9b06ba57fc1c7838500f20aac1104cd58c0e329c407800300220814010832d1946078c1c78385071615ec19b8caf00f2)) (q (ReplayFast.packedGroup 6 0x327e1d58c9e9aef010ca1e4d6d80da52526b1c58f2aa9357e22b93389ab701049e245338c7a14ca6abc19b2af9354e03894aa9a9f0ea4ab34d4b876e53226a2c59d29d909ee027827a9a8308d49cc4d3787620722103c613040d255630a89549a67015c9fb4d2f88e64ef221ac081086934ae02b92f29a470f3c8e791c31a45349eaa5928d2371348e39581d30da6347e0a8853a9a3b161c26785ae8b2b1654ae14d19a4d247b41404d17827e073268ac2c702824bda688c855239e470c684c1d50526561a680c3ab0b2e1e1c8e981bb2a1e478267fc58f022e0eac0dd4cfd8b460f6439d4cfba39e470c0e983150e5933de0a086cd0a1933ce067958299df05548d94ceb8dce0cda672c58b0b5933662658cd899c333fc67e858090a3029c01c885099bb055c0e94cd98a9616c266ac5af251e207c33c91cf25be332606a81d4997f12042c68562996715942b78caf8d9a54ca651c3b329e60c0264fc5970379326e3719348840f013c13f8206905f183c7424321806e17dc41786230bee4bd401b8833106248ac956840f0a8e187a18fc32106e60c7a5fec0350bf220ba546c05f27d52566309827d0405255e91592672725255602a93da907311cc313481d80861814207481984724f3a40bc071020206640bd4775a6fe4cac9c146af9dc608a4770457f8c7a1a2a109c31104250cb603b80e4805f00bc651832d00de3712196cdc10afe1dd403a86af1b8215fc3ba8075065a39b46998e4f198a12b4744432d9b8215fc3ba807300e201d41968cc50ddd0cb62ba857b0a720e141c782a5065a205c7348c9b1b0e147459348179b82110c22d8d2b1ce220742578e788eeb10e4a1880031d6603b48f692590eea39b4734844f1c8d1dd63ba8e4f0886392a3bac43d08763a22377cdad0d5f36e421e8db08aff0cb4357800301da50c40d781b10dde00b41fe857e8ddf0e140f295c511ee36941478d188d5f0e3c2ba83850af601d404b807300e20254152853916424f0c6bf828f1a2d171630285c48cab05fc0d245cb82aa35da2e2c043102d15fe6da8e8d1b61141e318806d0d264b3a1c5c0430c0a4a9a017cdc1005e0e2c2bf85071c361714ae5457f871610e46e08ecf0a0d0e2e0178dc10a0e0cb41c781af035a0e140d886af0b8a19542e583fd2c2211a4a1a82a51ace57b44ab802d00b201fc1c58cb301a50e2e1c2838f054a57b44aa8959071602343b487670d2615fc9928ceb1a3e35fc71188390e1a0ccc5ec457f8afe15d42b6857b1a12385c936947d1b291abe35785cb8b9636c2357c6af005e141c1968dc107fa58449a888190eea32bc6d683fd2c2206c40d7802d03c61bbc0d68037011a1da491595e90b8610340698267257e131481146ef8dde37fa3bac3fd005e58443ba805f00b6347a3bac38507fa00bcb08838f054a06c40d78819005a078c54686af0a0e37049a88637065a1a3c3ba46ef835a06c43778dd290331abc2838dc126a20ff40179611065a0e3c1c2805900f60a9440c880f0ee9206631b933e8eeb1dd434f8e4b2c0e00dcaf34775835a06c46f68e5b0ddf34dc95f46af865a00bc2e580030d5e01640108e692c2201fc03d8cd48d5f000c04286af00f603ca357c00300b2172c283832d1b8233dc40e8031011a1d9c34980591cf24c9470180792bd5172e0178507065a370403085cb006200cc32a86af26ae337467d944719fa33bc0ca80910ece4ab49978d110c6a12ac64f8d088d5f172c01a8da11b8200bc0d681b11031195601a8037035a06c42e292411032376a2e5c061005e141c1968dc1035a06c42e586af0caa171407480d304ce09fc66c92bf0ddd195635785cb084200bc19686550eea370440781e5017206bc0d88079005a0fec9388061065a02343b392ad0ed248ac74a8e4b204618a4a1e86051a0210a232ac06117fa1954aed8077011a1d9c34992ad2c0e10a42558e172922365232ac421263e57ac32a8e069967099c13f8dad257e368264ac0212599172e6e08507005e172c001801f0c0e18cc01086570bde0e2c2bd8c950d6e1b1c10292c70cdd325600f86070c6600849a54839814e51ea2e5c061065a02343b587c10ece1a4c3b4800307ea00bc6e085070c0e15fc1c78575070a15b42bd8c95055620e431c807d1966170c2e586291a1249b46ca9493014e33643a7820501fa08841698cbf061606241aa4cb380c202343b392ad085232cc6ca851d1d4d32ce25b8d170a3a34ca64ac061011a1d9c9568693000601e403b8bfd085232549928d7f0a3a382a64ac00300f201dcb014bfd8c5218c470b4839884257ecaf69494903b007c01086070cae18cc2f7868b0aea0e141c5857b1ce9205e2069223254d1716237936c805f0044283838f070a00bc31c86af0b8a4fa2377c6ef1cb51e0664a818f262e1e922e2c0110006171435780e925491abe2838cd11b8100be01785c51b82141c303884d0022380c70b95db2bf100be2e2801100060144283832d1b82082402f8e1b19a2576caf6802f0ece1a4c99282110c6239e2017c02f0119195602f8209011a1d9c349932528ca581a2e2c0110006141c6e085c5102e017c31b804f009a01440178017002200646e08607065a32cc32a86af1a96023495f876704ce1a4c992936f1ad91abe0288cb300be013c017832d1b8202343b4876724561a4c99286af28ee) (q (ReplayFast.packedGroup 6 0x473c8e191e285c71b042c7811b05c54fa69f491e0abf7046c57f55f9874a37b2af7d4ed2412358aaf5c3ab2bd557b61a793c31b1d57ae433886f1bff54a46ff55e98dda1c52af3c67d0d02301aaf2c5d30d19578e0ac9538abbb0b3419b55db875e0fb29d7c3f5275d0abe8e791c328f6561c06a82aeabaf09bc3e142af8cf20aba952c3d92549575631b85eeab970de419b55c7a386562a14dc38905354ebe03693af1ad9570e3a1873aa37f0f443a186e7237d073e1e387b9239e0c6c0e79595841203541524197832e1e22a94c3ab2a5154e61e49538ab130a04abfc6132ab955f610b82a4aae7096c8fe8283009e559e3068204aabb01241025555a39e470c90a838923c5554e12d886310ce1e4c8f155358dda05bc3eb92810a7954ce3068284aa531e1c8e991e905b64782a8ac6c90d8a381aa87c6090da138e631c8e38aa1b0b748f054f38d921c5aa76c3a30b2204840dd54e18b2e0484a9a54d38f9a53461de83e290c70eac2cb878723a6218a8f1c3cf23c537c61e38df090c7327c4318724a99318d437c54bb8f0e06ea7eac2dd1fa94ff602b93fca9571e243db82de863b058c18e952f03a55286a508c0f069a30f2a50c343068e30621f4c3d307d1527e42f87631b1d527636485eea92b10041fd8508a927013c02682fea7b74f6c3e5549187865482703c6871c0d522e0088146a9130f3c0e9547d879e33eaa3dc3cf03a951e6a1e804905fd509e0a894268f9304cca039582894312843e49562a58f4b1c61e8a7b06962d42a3ac34b1fcd51ce339909ea8cb10ac23e545d8d725432a29c60d0c120c12399c67901aa0aa20fed43110a904f609e81fd06090a6e399829aa89b169439f5441aa5e0c6aa1ec2ff27d6080a363c2c70d961b1c375533b8e3a4cea14dc29b066950c68e194310cf2561aa18c3c7239e470c0ea831701aa1f0c12882aaa847503403e82a4862f0f24395831703a5503615582a5281718fc9694ef79e0a3be41178ef68f071e540cbc783032d27c64f889f50059501e9f5947505fd48561e79214a7ef0f64ab953eb85fe185c18153e98d721c5a9f3c047028d4f6e8e1872aa79f479c8f04f2b892635da790c76310d93c467908f11048a3caa9e2c5790ad6142a3e3c7c71df640cc11d904aa7871ec41f153bd8b224ef29e0c591073a4ef608b81baa75b01bc03982a4a71b05acaae42e787660b9c9c6532b8bc2179c3455309879e0b1c19a93930da605449844f2384623c8a36fd32b18e51ade1d591e889c7138c36f86c70d6d4c1e1e793072b0d4e6633e90a2a3930f3c8e45393858e0cca9c6c27907294e0642a91c31afd4d9614890a0a6af32c41258cc2852b0c3414a535587120a029a8c3cf1afe058c983534ba696090c11b901ca6973be41158ef68f8f1f1c11c82371e091f1e81c824f1df10ba61748394852b0f1418982950f8d4d2608681a6a68743cc7988243216d4ce63968d0110cd4cc616386e706694cae5f4867f0e9249c218fc7bb063d472612d82a5241e035433c91c8a63f0aac152863f263b01cc9695317a38a562a800c0732001392e1ed8e4aa5ef13d439152f382aa0c7270bc59d1c2d4b5e2c984970e494b3eaca9233043e01f429e526f858e3b6414f871b24dd4b361de834907c51bd608686f4a58f4b1c1a9834916894b1e538834714794aee164810105fd4ae61cf8722a54b1bdc39f528b82a2074a938c691214549be163829f07ae1c74375526d8d9a497e09d8304a4a71a249454e4b8d121a1c725524180a2142a91bc80d0a7948d60a88332a42b473c8e1872b2976074a8f5c1e91cad3b4e1e18ed2a3c7561c92981d4a1b3482464f4ee38dce054419b4ee18e3a097c1ca4ed9876607ec36583009da721544308ecf99f637fa765c6970e493b160fd86cb06093afe26f93009d73165c3924eb3a3a61c92757c1af059247aa750c59707563a840dd4eab8c9e3a9e36587129d4348248f04e9580fa088a095c12b027a00b2746c56503993a2626c8cbe9d03473c94c4e798ba64d92131c38906f60e3c1314e7582c62a4a738c38906f60c02736c12700593146538815718a11ade16586b69cd3014c1014e67928e252c2f74e638cce2eea72fc5930b2e2bea72dc6e52719395e164802c9ca726ac1a389209c970ecc8f59201059617ba37ac6b9060d1bc637a86f09c8f0a9c71c82aa9c7f014423f4263a402098c1ca4e31877e38c271cc07925a538c61de8bde9c5357c494d4e2580a2107a711c665213d387e039821e9c370b9c1ca4e1782820732707c2f30509382e1cf8dec9c0f1a242f746f18de217ba701c3bd23ed37fe3e883e29bf7478408686b90a1d37d61e081d49a8b0ed46a24df182c6074a6f6c6652afd37a609d850e9bcf096c8dd46eb8bde1bac10c83349bc7199c84f46eb8dc21bac2f74ddf847e524a6edccf32aa5375e01f94729ba71894a064321887e0c826e2c47527651dd631887749047115c411455f80be5282245c55f091537061cf95c69b7b0e9ca694db580be52726d8c44b26a936a622592b89b4b0904a454da18c0a502a40cc455103134563668d1499ef167467b4d9b87b256226cbc4df2b4507ae01981ea9b2b0ed4a8a4d8f874648520f7c03f03dd362e01d93ac9b0f0104a034d8580ca4f0226ec3f909b91d360ef874c84b3077c12c4595874e16526bfc3c929c1) (ReplayFast.packedGroup 6 0x24ac1a38c0a8b8b2d2438086350dfa1c14327860d0c0e182c8848f3b0cf644cc59f8341222644bc86086650cce1712899c7010c6a1bf4382864f0c1a181c30591091e760b0433d4b498e0218d437e87050c9e1834303860b22123cec33d8b4905822cc25a4c64f0dce1c0431a86fd0e0a1834303860b22123cec33d86d316920b045ae4b4996920ae415f82c116422c3c1db957296930f0caac82c12bd62a7a33dcc1116921b9c2ea85f10cf6317c905867d21be0b648d8467b98be26dc4d99113226644bc86086bd0cca19846bb87d5105219ec345913096932d246088c3706865b4c8974f3b8be25b3cb648c3716920b4c495834b14e649b462c8f3b2da7199462b56c996921bb41638c5b1db20c045d096c90cce468c8bd96c30a3a492480d492ba22644bc86086650cce010c49556d18f0e20848dc56cf857e0b046518b0ea20345c429a880d202e0c4488056cd8c16183486a90c5219a115c4248f1ead9710cc88c56c986ee0de429a843506655b1e2cc8508a51b16bc946872aa28f451c7a556bdad7a3c7c1158f3ead7b4d0c7a58435087a3d5a8d7c3b12c913ceeb5e91ae9e335b1c78c8f3b04563cb2b63d6c7048608dc85856c7a17a08b487651098e021c141f741f7808608ac0fb91090f4a13c48cbc7dd082107de0fb822b05b2442287bd0cd21ee08ac88c4857808613c416c8856a28f43141219112a243408c8a391972242010c278885790ae1042890d023232e0b6489056c580e6088ab61d12f21ba08ac883521d89e24872b60d12721aa090c7b1548b803a522ab5fc441031245c429a9016a447488c20856bda34613c48ad50cda19a10f486256bb82aa0f1c70d56b98b324752ae4c0130022027cb0d534fab9219b438e934ea67b1adc99e81d2ad6f363c99e8cdcabc70b14af1550b858e0d6ca8556b587b61ce2b59c637085d5ac63268476aabf358c360955ead5f01e493d546f8442087c2e9946ead5b07fc10080110ba64b4a998c35d2661568e2ce95a297fb091c5fe4e7da90a39f26d8c0351b6152761e3949c9cbf162472f4d15876a3452a02c3a3280914ce03f8532ad570e3c017865f06fa0a1a66ac3cf19a956a62c695a8ab4b0e7cad2551d876e54729f6c15127d920fe1f9883e994f162465353cb88264f2c01650e3873a438aa4bc6ed0a6d34461df8d1082871b34a4a814326ea525c2874f439e8611447ae56a9a3ba0bfab53c16f26d15056ab18ab0844f089c38949dda82a27742a189da9d670e7c759526d86d249b2b52c01b0022034aa0ac5490a9e27f2871d3c303793cce09394149e473c8c87182331e653c8e1248f22ad474824ab156a187823372b4fc787193e02e41d98287071234028e0cd01193e0e248e04f399e7216bab4ec6450bdd5a6e9248536a1f3091c11690f8ad3315dc2b4850cad2f0e041bb8300ad2b04cc0d54f7589363dd2b49c105028d5a0e0f19682ad230f0c947568f875a4b42b46c389058e391a70bc3b51c2d5a2e24d89d6a79713849e5568988b244fab43c1750a714d5e9ab8249049a38d2b42c39d03795a06b409149088245aab41c1e705055a062268459226959fe29a8712acfb054429e567b8cbe00baa0ac4e5282959e65d0840517494b7693484170ea21854182432387924b741915677acee29dc2a58c68acef15442a18a78aceb0e7caef567382a2386a3b2c76503a159c620d80170bdd4f2e16493caacdf184ca52541585925052b36d5b903a153d61c0810aa17745848c0844d1eb142be1d994f4a057184420b4e258c223892736c0471cda028a79cc79103a5386eadc81d285db0bb470d4f178e320b1c8154f1380d2084a788cf171e723c4c11782471e213ce678b824f04723c42789cf13047642aa78bcf171e7208ac1218f109e7343ac1168f389e2f42ec85782371e2d59ae1c4837b060d59a616481270215599e03b8079272559968e7929a9caf480472b8394acc701d407b503d85260a3c81e50ff85260a3c87f56618782597e2d7879103a959761e095baacb71fcc2d851e3a386473c12d83d723c559662ce8d4aacaf53b499e8df0acab0074008814ca93b058c0eb46c58d8a5272b29c3cb19b9594614380532a31586e09c81aa9d730eac3c391d3193e3ae405c961aac9f562cb26d2071bd9592e9038724a93f165ca4f91ee9ceb4bf4a5f81c498a339d462852f3878e4bca6cbc59d1b2d1e0601b87808f3f023c3cf92a6ac9316740e54e7582aa39d2a50d4a1168a2ce41a08b50ac8f16742854eeb8d82048477555db87aa576ab22c1e90052007c0bb833c863b0b141e3831cac870f741ca5641843e387c03e81a0ac7f1b34a85563d82c654e2b1dd52f03ad073e0aa81ce9a2f16741db80d11a2d58e60aa8ff8ac6f08bc7ad5635875e53f2afdc1152bf558ce1eb9554ac63470ca48562f873e1c9235ac6410d694bce3ca87bb25e558b61e383cf18a94bce162834525e51c9e1d28726ac57474c6f65629a4162132731c6651cc5589e8e894d0aa1b54a43c951e9aa1a47a2b12c6130cd9588e3729322ac431b9c39f561f875e58763a194fcac37197c14254ab87460454a558d8eac2f1bdc991561381aa37d2b08c8630f99554e1e983af2aa558361e78e28ac0f0f5c8e442e1858a0b828fdc3c323f55816285850d0d92106ab01c6a3212d453e36b914eabff178c2f4868aabfb))))) (q (q (q (ReplayFast.packedGroup 6 0xdfc5ee8d91294e0a1c6628d83087a36325eecdb30e3a1c6c0f18bdd1c22348430685ef0c6633d625b8e1897bb36cc1c38391054a1c7438d8573071a15e40f18cf51a7218342f786350c660cf42a08d4317ba34fa67acdb30e3a1c6c0f18dbf0c1a17bc31984b71b8d1ebe18c84390f5e0fec2ec85e1231219447518e73087a39523d7c3910afa33d43d78d3581da03ac05b4cf5809210e4051818106321c741c8857d0e360dfc2b983870ad60e342bc81e3005a03ec3d780ed01d646c41698e6d021606740b3947927d6503414385ef2c8233148c48cf51cde3a8c6708e511a6a38cc706863321fe00f405382311a5307749d74cf599ea381467c8d2d1c9235740ee806507e613cc4284cf5887a33d46948e011ab2389c01c80a703ba0a3c11893ae8f5f10e402480a3063215ac2bc87af27fa32bca2c4d7b9cde3a8c22291208f5f1ebc6bd8e6f08763a2a6bdc44f087a39aa3d7ce491c9a110c728431988721ebc6bd804900ea028c1fe83910afa078c18c80ed01d602dc01691b11e664ed28d8c39106fe07fc1028613050d0c6621c8319283246c421c8319283244cc31e86a7232d5066b6692691ca91ebe18c96cd0f5e3954965d6cd2d7d1ebe18c846125961ebc89952cba8be44ba6bdc319196a44cc31e8ccb2d9a330c34d8d7b19790c66965831908aa078c38d871d07fa17bc3d7c63d23410c66965845508b210e4a0c8075198108560ee86ab063217443d78214a5975b3421c92cb198601d4a0c96cd2596330c21c807500920ff40f19395040a3844b678e8f089e3a8ab67c1dd05a6028c0c083f3072215f407580ed1a72340c05b8065005a39b407d8d6910a213cc75156cd83c61834aea56cb8d463a4ab4ec645010211fc92c53958e3a1c6c1fe969c9d873b0437d8ec2a6531c7438c939485fb1c74994869d0cda3b1a103c2fd040d5b2638d87190c860cc437c46638cc6102ab61c71d0d4619b46635455997a116c66052e58d4639da64ccd3f01d2342a3f3ce1100be3aec99287ad0eda1e84681804f0fce18ac0f183fb0c3251547518e73096e4dfc69c8d91193201dc01880331a064b946b44c999c22017c64c8ebaad831c0c76156bfa26618f475d8d7b0d3e3a3a66bccd30e02335aaeac71d0e360ff4aea56bd9da21a5484e560f80620232ae1c67d17e54cae38c932aa8bf1c749e9c7190afd4dde2248cc0a6871164a2f52cb88ae3a8a911c4611cdd47e6751844d19812f7618c852517b9476e8ed8cc11cde110472851dba3b632d42258e48a3b710f422b8cb89ba701946e951b1a36239442288e8aa363115422d8e4c97bb0a445ee51a58d3a371a8d0c69d1d51465e34e8e968dd31ba429b517fa2fe36ca8c4d189087e112472851899cde1154724517f889236ea2acc1930ab145ee0cc9244a2bf38ac0368dfca28f38240368e6aa2671c7438d81e307f618642f7512387fa1c7438d81e3224617bc30e863d27a644be34e8e5ca24f1a7476351238c26185c89186250d463852891c6a327923b22890cea5198a3a2a88cc6931a82386425b8e04a227369c6a08d1aa21338346a08d34a20317dc2fa8e60a1ef18c41148d8523b60e2a87ac273254d438600d8488a1bf133c3328ca6a1ab0ec40e2462d8a3618b436d50cd9dee091c11d901c832f045c0cb93bca18b19fc947500f8752199c6534e4b8e32392a801c5892cbd3eae1d788629f371f343e78f7f8f0e474c3f9814f829e47827bdc3d52b851e0e0aa929b068a1e0a7b6c0370bfa103a3cfc273047e1e7a3bac22b0ee9144e03880470a253cee21c81f70c6a194278fc90312120d0447e4c0b86164dda3d0c0310f4124ae01a960e90af062c28e85588f7f017c3d0c2330119171623a8650882318c496542f78e021c1482a41f785ee171430586070e0210440fb915b087a45ea0fbc41105ee07dc2e2860b0c1a17c438286fd0e024334833843d008644648bf943b09e21e943329196882318d4208864f08650bde208892b05ee1c048b842f78e021834303860b0b8a10448a887bf0f421ddc8d190d50876010c139918901da03ac7bf82f71f551efe38086fd0e0a1834303860b03ee45443df90d122464684021943a8f7f435433dc2730715104630587010822454438084111ec61c04382864f0b8a104489381f70c1a1bf401b844121aa5afc8d287bf06164402208c1f70b8a182c303860d0c9e17c438286fd0e0210447b5845722b51046208844b08ae444c0ca913d22be431429a8035201e1efc1858311101a43d2208c6670cca3c7c7b68f4b09e20e2c021922283ef1714305860d0c9e1c1431a8701181607dc8a396c108ae10f4b5e8f1f0dda08ac9a18f5701024b4a0fbc70103ee302c306823d21a907de605860b0c1a1c040fb823d218907de79d86670cca302c2e2860b0c1a193c2f887050dfa18d4380844f087a448442b86ed263a43dc0fb90b70a6a01d40769435258219ec7bd8f9b200601a486f803d06220a5c315841123f2085242bc43d0be22124b66885722fd3cee2e2860b0c0e183438286350e02456cb61843d00e64b4c8bd86ed1091302e2e2860b0e0a1c04893911308ae3cfc2e287010e0a449c3059113087a193c31a96ca9693407c819822d1df524ae32786268cf7431487084f121a91716884860b0c0e183432785f10e0a1bf431a87011e7619ec5a485c51662) (ReplayFast.packedGroup 6 0x1ae6788d0300d6338a3edc093084211da035c06b042612ac3ed8ced10a6342a3edc4ad19b5154ea35809308420c643d782f30c26154c76447bd9c7a244c38e871b070e0e340f1860d0bde18e431a83351c3a3b5c1898b408cc7024c489831916aa108438e871b03c611dc3068e488287024c21083191ac2198c5aa93c502862d7c6b2847909e20fc46b84663892612546b5880f19bd18b63518d6a82873594049842106320dfc1c681e3278a050c30b860d27d635c42a9c4771929050e210871d0e3615cc2bc81430a6e35cc28d891b16b2102eb5885ee8287358438e87190956484c6b7409386321c6c6dd85531046188c0a1861728d64f1436882f51b5e17dc1458d55012635cc37d8d748127108438e871b0ae61c642bc86d30a36024c29b891b16de3544962867d1add050e41186230aa636ec0a1842106321c6c2b587190af2078c2849101081639843258831106a1a4c95687c126fe360c31684f51ab22f7423d8cb5192a4d1c30f82d305e6399428a85471c4e24341aa85d3263118b673085790ad6142418c837f071a2d5c23d8bdd1ab218b43ed8e268c5b0e441c38edb01d6444a205cdbb0af215ac28488230c46154c0a1842106320c84205866316ae11ec31687bd104a20cc145922b256600f40768cde8f7b188c42b466389e213cc667862d1ae1102e41185531b760c842bc856b0a12188c18c840b09e213cc6678d7117ba1ef46cc8831255a4dfa205c823220236ec2bc856b0a12188c2a9814308420c641bf838d16ae245423d804908162f741818205166a184c3318857851635c2331c62307ea209435e883310620a2c414922b0cc635aa205c71916d6188c21085730af214e45b3851b0a3a145c6cc93c9106648ac205859309021d4c433872a9047050c6df47db86060b6c59a45539b76050c21083190e36154c23d8cf51caa330c03087db0c2e51ac9e28d690da2208c0c884f305ea069c3aa8e351d8208dc9248e108fb7050c67a8e550aa6330c01b8dbb06323af42788d5f0faa1f6c3ef92ad24b61dbc9a388571d8236449248e111b6a5b0471a4cf58aa633d41268cb499eb050c2a9871b26ae33d4690c61728d60bd49e286d099eb050c6dd8553084211ec18c871b0ad615e42848cf50c26093466784f1046a276c6568e851a371a746654cf58aa61a8c648c24d198d154e6dd8143063201242a9946b07e2507c1698cf51a3632441258d549a370c640a18dbb0092154ca3583f1283e0b4c9468cf499230c640a18dbb0092154ca35861707e2507c1698cf5278a1f4c27987d5255a346c64886fb1c893246210871d0e3615cc38c85790a6e390428d932f13fa32448af92c50cfa38ea68dc319028636ec024855328d60fc4a0f82d3049633d672a8d691c6a13cc76180058326146c00287548aa7050c2a98dbe97bb01241bf856b03324a7c07681ca8aa736ec18c8391070e188c88085531cc233d49bf8d9917ba3b6c11a8e1c97bb154c5ee4cf586321f8c9158d871ae218b45eec24b1c7918b63d782f30c262f74a5f45538aa618b2408cda7047236aa316c391070e1c6407582a50d2208d467a8d208aa736ec31185790ad614240a183190aa6346c9bf87e51022367427884f51cca3564355862d06160c5498e8e270ba61eba6cec51d0ae610842bc8537063231e48d887129a3715cc2108dbb0af215ac28485530a6e050c18c8391070e346c76d8d9d1b06146c2788c7923631c3c024871909a603b43a4836723613b6e039832901d6503470f4d1b8af215ac284855302861c4a2a9c6231b760c649c892490aa64dfc68d45538af210842b98dbb249214e49c886d3097e0c6438c87e524b63b6c94684f10aa54a361258e269db749249c88d1b849636022a9c51d1922154c2c4928c99af06349f9490d8d261c7438d8719121a2d742f786430c76380472e86851ad932565ab86c1166127e619a82372551024e03680928f5f014ca2241438e3a1c6c2b581e30c1a335c68d87af0c9a17bc64a80270032559c0a18edb0e321c743458ea903c61c6c4fc85ee9db7078c38d871d0c1a17bc0138c950ad60064ab381430e321a2c9bb8edb283227e633e89f8a833397476384f10cca27aa76dd4190e021bf476d54199dae1c1c76f5377884215cc38c85790da6146c29b9377275f19f45095377863239747548ec71da200dc2fe93470fc648ac9598d8724473b34a358d6e93f31c644fc8a090cca396475284f309e235aca358ec8a1ff2d7433f8b209a3718349bc8dc70722346c3069379070e4a1c31c82a719ae0c646d382912d5e2c841198da69a3718349bc8dc7096e346a66bc60d0f5e34fc66b8cc69a7f529c5eec39106fe2f7266bccb50bfa34fc66b8ccf196a183421083190e3a1c6c2b9856b0af2078c3698509198214dc278851b18f227f4724c64d0bdd34fe65a831928d63274660870b0dfa32c4669851b243d1ebe38e866c86331ebc18c8db3194a112c6dd4d399a7232e4735845d1cdd34e669c8cbd0886330269cc44708963a2a698d377197134b6226922297bb03b414347af86321ebc5ee8387072201bc03982a50e321a446988e6b1a5a12bc73d4d31870e0e4415287190d2234e469884ab1a7d34e638c8691096e12b474b4bdd86320e441bf80ed1b662f7421f8daf1a6633141434bdd86321ebc037807300e203b46d983910042)) (q (ReplayFast.packedGroup 6 0x1ae021840e800b078c38d871d063201ac1fd861927fa44cc169809308123a2c17a8e2f000a13a417e8e8f06ae4b148cb435787f61c742be83930ae615ac70483570a7e1ad465e840b1d390d5e704824b1cd64d6434e8e9d0c763a5a17ec409012601ac17a8e2f1d1644cc18c96cd0c6a18e47358e9d278e3822002c40901260bd47178e8b00d644cc30e93fd05a60c642b98387071a15e417e8e8f2d9a18d431c8e6b1d3a14dc19a914719ae1d540028d89032a358440b8cbc85fb102404982f51c5e3a2c0359133063210aca358d6103260bf474b863d0c7e18ec73591470eaa3a7217ec09308123a2c17a8e2f085651ac6b0819300d644cc30e93fd05a6186418c87190cf2092c17e88350f82496c1ab855d07be169c3a48e9e8857024c204831900d644cc9fe82d31d1610ac74d42f581261024745806b27fa0b4c899861906320bd43d78e9b1ac213d43268e8f085717d48cb863d0c7e18ec735914708563a72326c06b27fa0bd430c87af0ad615e428694590c9a44ca204c06b27fa10243669462881301ac20486190f5e15ac2bc850d28c51026035840928c5198e3218712881301ac89993fd05a60c64274840908e211bc2318663196238d47198e3d1c5617d4030842b1c8218ec34e8e3a8cc701ac89986630c8618ec204846f08e20c649ab87bd0fce330a3dec06b081211c423793572266198c321863b08c64ff41bf838d060604ec30e86190632346c17e88310d261ef47028d3b1cf51ef61c88387054e0c644188061106e1db434991190f7a38643d08c988f7b1c649928e0d032a4a0a331c06b081211bc33147a9875647dcb0046c39cf63b4428d8ea881271a9c049442b8d564cbc42086c28127024c035840908e636fa204d26900d5024e049806b22661a9c9658e730c661a7c73d40938e3a01ac1fd871b0c32102496291330c721a9c049440980d644cc30c84092d861a7c661863319951026352806b22661a9c34f87a91d763b1c2158635101e102476880311b523aa23d4c06b2266187418c87190c663adc708880f1a0600c498a857e8dab039c36a4663a4ee4ff2215c2331c31102e0ca87a8812712ac75d406b812612fc035808510525b34b4e840b10525b34035809306321a8472a8e11006e17f424987bd0819102e33188292d9a3adc353809280d701ac20596cd01261a943df440b812601ac2058e730cc61a8473b440b881610ac3ed86630e3a4f4c76347db8d36024a215c40b07fa024c18c871d07221c6c1c3856b0af2078c75b8e551986203c3098d03272a17bc24a8e110c7a3aec153829117da2c8c21580a104623a8c5fb8a551c6a151c3ed850917e9102e6df86a1012701ac049840b0cbe208c48689131ce6330c34c885692275b3469f8cb8921b208c049806b121a39cc489870d1d0d244e03589130c9a01ac205871d0e321a643458e7a92270c64943890f9c560e1c1c686350c723a0c4fc8e04921b5b344118dbe90af11ac9cb8dc69047208c414c06b1b65208e411945f1b8d208e049869508151f6e38d8d208fa70a44546440b80d6102c3dfc6631ced1ef695e87be88170c6438e871b03c60ff4b66840b1caa3adc40786131a064e542f7803d1c22187431e8ebb052215fc661804900ea11acb6782048aff08cc02f943688171c7438c857f08151bf69e692b28817078c2058511272a184c359846b1921144611a8da6881744bc18c81e30816449c30993952245102e419922b06321a74763880f1a1600f475487d32566488a049c71d081601ac73596cd0d463a3a035c06b012636da035c71d0e321444925866300d6154e3528eb680d7198c288806b07220dfc38c86d50aa602e414386fd0092482c10146fd8d42324236ac71d07220e1c38c868b0d2218fc152455380d6214c2a986d5049a039c65646d5846a01aa2a9c23519d914462558dc6828739343538e5480d701ac38e81432c4a39620a1c09300d639340a186a11ca9050e306809300d6393438e871b03c61a5c72e8633265617ba035c3190e3a1c6c0f181430aa61834035849310ae2d52035c5530c1a050c035810d01260c640f18511278a1c6c36886fd0e160b4c7458e9d1c5e13cc0024511821a1c7438d856b0af2144474d88230cca215a2a9c14300d60434049856b0af2154c30b85110daa1a8474d84f70fb51b567478ebd092613dc5af4553828617f4035804101260fd418c871d0e361c640f185531d1e124c489890f16ca103433085ef0faa1a5c30e86931d7620a4962863b1c223b0436a93368aa71a8c0a1c0930e3a050c205d6251d25050e035810d0126108418c871d0e36078c9e281430c2e154c2798b571232102a2a9c71d0cda3a920a1c06b021a4f1404984210632050c323847716ae13cc27b8eac828701ac08693c50126108418c8143121a13dc5ab84770cc6154a0a1c10d06fe15ac05c8495039a2d7c55084f70242045c75e8b3314720da43de406b8ad615e40a1946b0a1201aa486cec9101e343a42bc9131c91208e5ab84f11d1501ae03581430126198c749946b1d363a2c27887db8cca2d7a331c71d2c4901ae0a1946b0e3a198c249806b0c1a19b42a9c60d0e3a1c6c0f18ec90aa617bc31984ab1d8d154e48c84f11d4910262558d0a80d7125424983190aa61f6c5ab8407081201ac4118d032ba6325a035c3190a2601ac411c80f1b85) (q (ReplayFast.packedGroup 6 0x358c4c583691a070284b4a4bdd97ba340c1a083471201340e2c4839f19eb57d4a684ced8fe646e25eec5890b3e0e7c1ef835706d22f7495c86b919da53443e591c32ab21b4c678c7490e2133b62c4839f03662f7495c86b9068e0da42ec80191162338ead78cf304052f761fe96a70b3e215443087d10e3e27241a38925077a33ea4e4d1c3239e0ff4b53859f13625564369853d111b05448d9471fa9a20f8c1e189b083870d5c4e683fb0802070c44683570aca27340e189bf0cca179c2ec866d07fa0fec200859f0a6e1bbc3a489d30da626548ad83c90e5a219c8e9871f2c0213c4466859d138922364e485430a96271444695a317b9070e6718357139a160c2f385d907f626fc33686652296468c3a4859f139216a440f882123a61c7cb0088cd0b3a271426c84f70ef23f7c24881c31ef9338e1ab84cb1399337e2ba85ba99b7149480348d183662342661c5a10a6d32663688716927f1994333893e992306cc4704bdd83662332420c3d3256d20a64208c9108922f741fd882920b932461fd8bdd07fa415a5eec841087a11541fe882920d92dae2ff90f496ab1d24846484187fa41ac21c85e10bb2194442049eb896e3e8a420c3fb210610fc82d4835ad02112c2308457226d208e33289f48b3f16942cf47e7a0b641ac2208f028fb70f1c79c46ef87fa1004a4b43ff89e63f221abc1b30bce17641ff83570b3619b446a8665098a41ea1abc3ff036616fc1ab86ef0fb6208c41a85e70bc20ff41fd85b908ee1a2c2d087010fce2104489c4ab21411f9e2f385e10d160ff483884af1f121f9c33e88ee908312b42558f91210e1f9c28d88e0906b179c2f083fd07f641dc83485b908ee1a2c2d0907d0e0241fc28d93ae8fcf0fec1fe847708f200ac00c80a101ce20b438394948fb70d5c2f385e111a2166c41189e70fce1f6c345867d20f91f9e41189e70bce17841fe868b0cfa41c23edc3571046279c25684ab23950ffe269835703661bbc468859b1046279c2f385e10fb60ffc34593988fb7134c1ab81b30dde23442cd882313ce179c2f0868b0cfa371a377c1ad11a2134c9ec435787fa0fec3ed87e70dde0d5a3f3c3fd1b6610fc4148dbe86af1f9c1ff83fd10520d5a1ffc3ff080216cc2da85808fcf1f6c1fe9075087a42323edc7db07fa0fec3f341b383660ff41fd8829106a415c82e844920b520d60d98829106a10f421f9082906b06cc1fe882920da11548354829887217842ec86508fcf415c221905a8f7f243435b4735ad461652258c1df03c20dd224dc5972a7658020d9c49b03661cd450184b10756165c01580210032009c4f88481105237b20d9c9130f7e134c83b88350e6a06cc01580190f7e0ff41fd84d308f202840a384b1122600843f3889d0b723f0c2d0818702ee3fb241ac735036600ac00c87bf07fa0fec26984790142051c23b84b1122620d43f3889d0b7e3f0c0c9870d208d20d683b85b5211920a642a885f0ec61adc27687788e6b20a41fd849b12260eac2cb85e70bc217640158021003217ac01389f10cda12046f6866510ba217c3f8876309461adc2ca80b9021a399c28786cd283e0a122cfc3fd08023ad224dc59f09621cd4410878723a6327c24d96008e6b244c2cb85ae8b3f244c2cb85af09620fec4108841106a27aa258c9130fb6165c1fd84b1106a20842d78b54896312c448987db17ba280a258c4e90962244c3ed859703660fec2cf8b6b0b5e20843c391d30d6e478427a8e511c9e47d2258c9130b2e2dac2d7881f10421e1c8e986b723c2324427784f50ef2179c2f083fd07f6454489a84b1229a1cd43454c9187f6244c2cb8b6b0b5e208441a8bdd966a27aa5b5c9130fb62d5259ac3ab21bd1f6e59a87db07f616cc2da8daf1b5a47d25abc763021a1ada5aac3ab0b2e00ac0108019004e54fc4f84b3587f64162489c9130f7d28c61d683ec922b0f0c1f14913899612fc1fd83fd08ee27e448985e70bb219b40d9802b003220a40a383ab07f624543c788611bda27ac44c81171f7e1f9c7e24915993e02e45188cff122a2262518c91513d5244e1d585e70bb200ac010801907f6009c453866d13e2244c6f6866510be456c8a587630e1a1adc0c9911093f312fc1fd83fd014211e248ac91307f6245424bc49720bd24561fd8f7090af215c4fe85510142228a42bc5430a96028444e48358f0e474c6fd86b68f7f20d44f1859710ae1efc41085af0986275a489c4950926205a486d2092c01215e1fd905b10ae20843c391d3193e5a2cb004857906a33944f148418f0e474c35b84f723c120d64eb882913b6179c2ec83fb0cda199484287e720bd20a61fd84010b3220a4285882b8d720434750482987f61004b6348238e32168c8fa4817a1b258023f3c4f109e63a823edc3fb20cd1efe8e9878707f6478435b86b9021a13d428789da8f3f011471f43278bfe1e7a192c32706491ef632b865b05551d5608d811515451ad659a8a9b022e28c2326c073105518ee02e80350312090c047455d8752199c2c487248a7f1254673435786ae420c83b844520d5140e2818feb0a3e41ca281c51d0a363fda215c42b1f7e13c47e6442b89ea13cc831440b895a3e4a204c4e129e90d5e1ab9079089241a21abc45b088641b218cc241047a412a17ec23d22390bd630784170a0613fc9a785b309a9024e32b95e50cd9) (ReplayFast.packedGroup 6 0xec41f3489986ae065c1ff488781421352440c18f1f6d1e46b138df08b3f5a848e895de8a831e44b5041978a82065c0e1859f10eb21d41cf83a512dd21d686f8899137d16ae26585aa8f0706cc43a45418386065c01580210a8200ac010835d13ae167c0bb454182ea1e0c1fe84010b4a1b942a048798b125aea3c1c4cb0f051e463c88cd88f0716242d7881f239e1e0c4518df1110d1e0e94d8a13078226520cbc3d50e8628c43a183ef07aa1d0c0e1802b00420ab40bb8a0d246200640a285e1067e4b4c4588f7b0aca21e448381971146221c44e88812cae21d20cbc7831202269c4d1896b0a96055c1d181968f07238446388c111b6152c3c1490787f61004285490182aa162c48089832536152cadc4901822a0b14a5582291f6522c600c85d9040a178401092d3005605141fd86ff0e0a286428789f92556246c483890111612866015802102ee228c44381631ff1284e94d8cdd134d28361ea86e706c20cdc1bc961c941358ac3e64a03873e437a4f7c3d513dd27f60d988bc93f3162c2c288da93df1d0cab445ab8a9616acb504899878216244f7889913eb152c0ab8e1a8feb1fd42d449f1a52a0f8a490c12112410bf612082fc90f31624458890710f2246c480c3c72d6e24024f3d1cf1be11e0e08d87828b571e442d549cd87965ada4d5c4c50902532a4c5c00527fd23a63668de8914f1b047e64823805600641db80cf2cb2052c0e245eb8d8240b21ffc3ff0bce17842ec85eb036623a4453839f074a0ea44e6898b1cce033c33688231f92383c9fd48a78bce176401580210032009c45389f10cda208c6f6909f10aa1d0c4d549e3898a55824d5d1c3036623a41d88a1929fe55ac4d548a7939a229c4f181b311d2179c2f085d90bd60afcb2c8e6693c70b4c2f385d90bd6280c36886c113c5229e4538ded13e9229e4c589f9114e27340d988e910c21f4446689ab13ce345450149e7931621843e889cd13f2229c46689ab058e0d7442d87fd10aa470c0d988e913fa279c1ae802113ae167c97649fd8b1e0ed41ff85e70bb20c0c33688230d723f8cad987490b3e28324fcc1b311d20ffc2f385d9026633cc3378e631f91279ea488a1893c719b4411909a929705547d7492188563f1242bd601240e561a1ffc3ff13c6215a377c3fd0056008420086ef2d0d215e08681c3114e280c08d898b076a27d42ec8019038a02e4067894b0406215c49086b91a9e215442e87f12b512486490830506ce0aec4e643ff87fe23a24f1c10d07f61004b2343ff8386229c08683fb07fe045428786cd131527761ac93e293b708fc7fd48d5875a23524ebc2c707b233aa4e4c4411e09271685a82331e3926e61b58999814206aa3d8c7b1037523561638359060523361cf92cc90af19ac4a5465589864a5a1ffca03022e229a1f5cf0f045a41020e1c65506ae0fac4e6858903860fec20081b3119a568c4e28d6310be1fcc8dc89cc87d7070c16983570bb200642f583fb08020dac10283eb124206cc47495a314061b443609051047a40b21f5c1c306d60ffc1ea87432ad20fac1d785d900320b4c10281b3206222c40f688b687ff16241ff81c3074a215c0d989f90b5e20848e98ded11a925de0d988ee90af176400c81c305a608141b583fd0bd60fec20095a30da2234442b892514121b042a1905114260d0cb5389b090af070c1b585d900320b4c10285eb08020fecad186d110ae2346844904905b2409242bc3cf0b12234442b881f1042473c8e191d303a61cac6b1851f13f923461e783fd1052473c8e181d30e560544369853c9053162440f91b887ff0dac0e182d306ae20a42ec83fd0bd6278c1ff8d3713b61b443609051211227742cf96a713ce26641e78cfb10aa358a1ffc82911a1070e41481c311a220a432a81c3137225dc69b813307fe276a38fd08d20ce13cc7e843ff9052275c2f385d907f619b4332905f07fe42120e1c6550366070c0d9871f06d617842ec802100322d2405092d12d2a088c4e44b49918222c4ac082b711792726102890112f74d2c5a441c3838625bc8f288cc8e3f0ec41d688c08cab19541cf83570e3e262c86f897a8e3f1c7c1cf81b313922f7445849199042474c6b1471f873e19544e48ce30b121c7c1fd84012b460b0448c8d631006215a671c357131624845eec34d2bbd272632a835707f610043e691d317ba27244c595a31ac6280a4e4cbdd0f9e1fcc3e691d30e3e10042c492b90d724c0442bc9c907fa0fec2d685af097e215c23c4bdd8f9e1fcc0d9835711d224d62c491b88cab1c7c0d9835707f6195447488e10b1224d43e687cf23a61fcc95c85ad0d72150c6f488da926b19540d988b1073e24d41a394d08cab0da438f802b0042100467b813319c62f7435c8d95058e195242bc85713b9338e1ab88291a06278a5eec71f073e162495c885f10c21fcc3e8893529a20d1c48d89190a8616b24e4c9dd0b5924d61b481b3126a272416088b093930b1c00c83b5026633cca1e499d87b24cc249ac39f06ae26ac86f899c8e3f0e7c0d983fd0b3e5a9c5ee88c7120e272438f834d057625ac6798934939327243e54bdd87fa5a9c2cf839f0366176400c83fb0802342c2c48bdd11de568c4928a09068e53443e691d32572358c35c899106d2338a685c39f03660d5c41483fb0802278c47495a31ca6280ca6887cd23a6)))) (q (q (ReplayFast.packedGroup 6 0xf9c2b9856b0e320e342bc8701066e14ec697850915ea306c6048c11182e305436b85451d612bd65c2800507220dfc15f8af505062e3a5c2c5790e0e15ac284800507220dfc38c8af505060afc5c28b8917262e348a78b8a95eb1c7466649fd86925832288c2d30e0e0b6c023856b0af21c0428881990202052c69785088a231c1c1c3837f07ce15cc2b58719071a0cdc3a485b90db6001428889fd1b4514462bc85730a760e341c383371b0203ac28849fd85b2372a16dc00513fa37646f982db1a9927f695a82d905ba35524eecaf5184a57bc63e46db8c724c72341c0051bee0b5c6b9451187220e1c1528e411a4a38cc6fe851f051e38b20a1cd8b257a583a033c9dd0286019c2308d2d28be4682033cdd10e1228643818067028614444fe88370eda1a0ca2f8cbc8d0700141c883870e320a9c87f8da7125637ba0a1c14328be46920a1c1430d0634c48c484bf198a4b9422486a322424622341c0670286374428887090e0628644fe88310d261a0c6698e211a8203ac6a146838af215cc29b85110d0615e42b98537000a27f4419883124ce1b6c6f0843701da33e236dc693090a03ac8844683995632e466084858a362d62033c143097e3744002870317ba32ac3598ccb1952334c65c81db0bf218841fa8d310e124bd46678cc1106620c4355851b255a210c9a286db0db210a41e480670d061214a7b4ccb8d6634b46e8814317ba32ac3818cbd800a368c6e78db31b7617e49a393272ba132ae0028241049a32a25eec703000a19345ee8da31b9e36ec6a48daf048218841454c9184321a2a5eec0190c9a01cc0f283910afa0e1c1c6857900963b6c69a93dc9257017c4954b49800a368a4eec9dd1b7d286600285f90bea37ca4fed47f0c96188471049f9a8aa117c2308e8a8dab15ac2bc93b88aa700146548273198d050e4ee81430daa27e42a98e8e93f31b5435396ca93a700144fc89d31bd527e613982711a0d1b5630e871d0c2219ba30ec00507220dfc14091ed120d050e4ee8dbf0286001435390230482465c726861d197a344c002902300861c7440987a50cda1f743078e9b1abe3a2a30ec6d50c3700141c8837f1955050e4ee814313ba374430d86a30d4a3a3a30dc0051d2637ac75b824108a21c2400c8eb7000a1c7438d861b1d9227e430e86250bde079470a49f9800a37ac02186fd1d4927763868dd093a709d467449b199961a64663496f800a0e441bf82830af215cc29b8ccb1d521b0c4b7844b17612646340867d180925de34095c292df00146f782731d8d259e16c8b30927f0e1c1c686d3066a4aa249ac34f0b3d249608b81b8922b00641eb825b058e0a7c75781b12d56524c01696672af923be00c80cb266522f67f38efb03063ef245bc0c502891ad63aa86b4916300643098e84915b0054988487590ea3c14119903890eb093411a8ef88fdf562c8e2929883870d6ca0e4019838600623c1c7fd0fdd1e063e595de8ddf33b442f46759f3220822f3c399069e0f8a00cc01913f110062d187368033100400c41978b0e349a00cc019032e274c2ecc5891a4d10063c085650dde24d440f91cf0f061e042b284010dde065c00c85a70bce1764336867510ea033ca0b47818b12349c3c047838f065a846484781832e169c3c089769133132c411c67d2d211e066a586758bce176433a80190e9225ba200c197126a207c8e184012922259a200d58b056a24921ffc39d12290d5e255907e8367090c3c04019836622c444c83570032213c1ff8401116d0ffe0d983570bce1764067866d06d64fea1abc1b3075e179c2ec8357019e19b49fc882286af22f450c893f06ae0ffc44c85af103e473c456929911dd22b650c893f06ae0ffc44c85af10421e1c40f91cf03663354456929b280a26c48de899091df470caa58966917b286449f835707fe22642d7881f238606cc477958b19aa22f249fc3570b120ffa479c66d0509208e0d985e70bb2033c44e882321aa19b470748b792ee27f498b947a8bc3162c69343fb9f1641f425b906880570f441fd402786b249d2010c3cd218900660d988b10bc200641e9825b13ba391a00cc02b00420064013938a909f0f4c9074401916240f44fe43fd819e0a02101c1550fb506ce0d9835707fe080c45b8b49097e403a1fdc3592871080e1ab8b4909aa080c20081c3169200ac0108019004e03a486a814b06ce5a3c0724203876253fc49f840103862d2445885e10bb20ff4015802100320fec427847b01da435410192d302960aa41b3885911e5213e2f385d90cde22c42f08021003211d4a0792d3055223cc78c870d21ba08fc7b544019692167491280ed07f610045ee85092bb21c2c4274ce3879e33721f5c3eb2061216642c823d048208a487548f99ee6408413b906e91e723cc15988f88e730f5439c4cd9a3a615725eecb4906ae13523aec75d0e492d262f385d90ce2286449f907a94330d5c26583fe920f0e444834a138b1e136408d955e93f30d5c1ff448b89b2045c245877893bb0d7c9d249bf875a27724d3d0db046a42da4d1d64b2b0d265605c80f4930712542498f7692df24fc84f40bb817600ba4b5c3af29dd246e82c8f7520f5241e00282829203028407b48e187a60a941bd92d091b70dbc6f648c7874e09d40de48c18cd236f2458c5e70bc2226434548a387624b4438694e4913b) (q (ReplayFast.packedGroup 6 0x15e400093b10c4607cc0fa83870c8617bc40d85f105b64bd441892ad26fe187c2148d7d19520164198917a870f15e42be80050ae615ac9d881f30a6e2d620fac1f1051200042bc857d000a15cc2b593b103e6019c288806b04ee191c1bf838d03ea1b4c29b8c212d521c4a0fac1f100020014033806b04ee079438e837f071a37dc321881b06022cc20f9c0050a2a146c28e8df72d9235f2000c06700d609dc002837f071a00048ee82ff1662006403381f104ee1c6c38e81e500d6000430a85ef23ba15e42b986430a6e0a240f9848503e90c86ae3885483eb38ac16b8d5c83e71a0c72040018032144403381f100d60794323871d0e36000430886630bdd000603385110bf207c414482770c8e07cc71b8e771d92188c97a82d9106620c493392ad0e2607d49bf80011b2610a428a96c883e700141c6837f00ce0c0428885f903e20a2403582770642259c16d862325ea01544198831106e499c956876d03e64dfc6d5801903ca0b646d88d0f1b32333c03e8101033222dc0164321800a0e341bf8067060209dc333890717110a2603582770a22019c002837f071a379471985f9048a0a2473792f51066499c9508d6523ba0c044b78b3080d709dc0f8851100ce0c8472886b3000a379471982450bf21c6c7378da125ea0b4c4b788332456499c0358d77071613a4368860f0cd23a92190c2770a22019c6e88289169236bc6d585f9048a526c1c38553064239fc29a80430bf21c6c915926700d635dc1c581f509d20b4c368860f0cd239da2a9c5f90e3632e46678da125ea0b4c419922b24ce01ac6bb838b09d21b44307866b198d0e1e1c38db28a6b20ccae886fb1d050e1e122875b293617e438d86231b424bd41698833106248ac956806b26fe13a41c38d710da2183c31643879af20bd60808199008e255a144c6b303e109de0f8851104ee14440f882890d66191c73791f90d4635ea144c4610892116c3598cb91cd6331497242778d6646220f8c51100ce3744002839107260dfc1c6881103e2154c4fc85350d860e1c36a8ca91982333c22a8cb50c2a477417a935b05fe32746638c97051209da36ac005072215f41c9837f0ae615ac1c6857908c211646f28ead1ca218548ee82f526b60bfc6b28ea50512338413bc2d704ee2c22361ce3308c232c229accad08c238321c3c005071a0dfc35c830110220e1c3618ca919820b64224890f197214d41998ca106222cb2361c005071a0dfc35c8301102211842268de51cde00d44b7943b0d861e7429a869326ba3632310d2070e55154e2888067000a07c44088dd11b5618846608de51c1a154c49f87748c4300144088ca51b4e368c0ca8bfd127e17e46d98dcf0a6a274a2abc34129a1084ea67853883e314440338dd10e3207c45a485f912ee084c2898dbb0df61f047108dfd1aa21884950819305161e8c93394031c02496c41983df009618543258749083a11242d384e91c0a1b542ab47c19b56084c2898b491b7625dc6a486250bf24a840c982d705161e8c93387c110660d54a3f831308b6112437d8e831d3a3994662945f2d791dd637d8eb0842736ec6d38b4912ee36ac6bc85f90ae615e4188806926ba206410987ab0892499c95086fb0a7636bc8ee93b51ab91b5628a94b283e3144403380050afa15cc2b58579143207c46ec8de51baa08e436a82db0a2635f418880691032084c6ee845b0892408c9d8945f198a37bc34a8dea8dab00146ec8dd50472379436a8d7d031a0c4498746d5800a37cc6f2838d06fe0c04323857d0ae615ac2bc85130a1a353427a8c1f08921c4c29a93b083e3019c28886470eea26c428982db0daa1c4c29a81f11c3a13d46a846d58ad615e41c685130a1a0b6c002837f0602191c60f967f0da907c6288862500ce1dd44bb8a190daa51fc419883124ce1a4c0fa81f100020acc10846d5a312012c19d81990da926c64bb86470ad61c642bc8e331c1a25bc31287130a6a39bc0368da11ca2012c19d81990a1a3594aa292a11d4a1e7434982110d2a0a343488ea88eeb019c28889b10ee9274e6d38f131af126c603a864727361c4a3bac0670eea14424bbc245045e37f23bad17f1b6636ac6dd8da70eea35e24b7ce3305b23ab24b3ce7f05b238aa361c38d070e0cd47198e0d0d863ac24adc6670cca2e2a487ccd3000a32a46588387071a32b419a86c384563a422a9c005071a0dfc1808e331d5a090c4b345119b7e14446e8806715ea1c1c002839106fe1b0c3058607050615e42b58509000a243c2a9896f12b637946f98ddd08ae32524b7c5790ad6142471e8b851929256e4ad82731d4a396476484572951256e5878b0905b2398422b8eac8aa7243c0028cb11952154c6e48cce921f00144ad8cb1047a32a2361c6c30bc61942361c0190e361c749bc87012baa17bc31c89770c3a4cb430e8391070e18e415385790ae614dc38c89b1121e34e4a2889d312b62c645838b150cfe1b0a4adc005047e09246ec490f8c720e441c382a71362256c487868112dd25de1c8838726f20a9c38380050e32476c4bb8e3b1bde3aa476694a91cb92e167198e2708ae32c257ac00506fe0e3457a45119b7e019c6e8800506fe0e342888af58e0e0c02288cdd100ce36fc57a8d2f00e21c1c28885790ad614246d78dcb1b7613c460f843d24c236ca57acdd10e0e019c288838706fe) (ReplayFast.packedGroup 6 0x22244b685db002e00a42f686d102961f9c4e042dd85ba166cab285b7073e06fca8f82bf10f634fc4a645b785ba547c15f892e85bb06fc2ed8017005217b40a282dd0da21cdc2db88bf12fa045c69245b78b6e046c08a88d68b6f007c0148fcd0d8235343a089f902ea252c4cf42dd8b32559401481bf002e05141cf95ff13b216dc46882dd1a0634ec43988eb1a7f0d3c8ff4d3b822a34ea681c8bf1aba165c43386a31d650b760f1909105ba340a468c599037e2344386870710fe475469c92f88b6f1664ab284e9037e16dc69f48d18bc6007c0f1870d0e0e1c048ea88d1247234e428192f9113d0b7684b82dd204d340e33e898c85bb0b5c16e904b0e12424a4ecc5992aca57fc7e88fcb1a0627647e34d0383c63eec2cc81bf03ca1c3438387011f7a47547e68d031a720b6419c89689a73007c014817693b317a42ed86950cda3f2227bc1e31dfa3b9c97f8f0b09ee25f24b9c0170052052c2ed85ed0da2223c4b989d90fcf046c45341f583ea1f9a39bc1bf1a72226a347c5e90bc61cec3478736937725b4afc89ba9acb433477b9039045a409a6b0c78723a654a48f4901e936b0d046aa49118bd2176c1db88358cda5a0a38fc1e503d24d7a0dfc1bf0e3e555c48441bf8e3e178c2ed8017003e35841b5896d037e20d426985bf0e1a11f423f85c1260648e241ac71f1ac20dac4b681bf0bc6176c00b801f0bda19444da86491aca1d042d19565193653642e089111192496436889c1106a3baa0dfc5e90bc6176c0f180a10ca226d43248d650e82168c64d85bf29b2232407689c1137619b40df8285127135962f485db139e57fc4dd866d0cfa19948d34d618bc6176c0f281e31ac2028432888589ac3178c2ed81e5003e00a40f481e3035206ac78881510ca2134c2df92e10e821c044e78911260605fcaa583cf066a21b41eb87992a0a254a488c017005216642cd814c8e3f24441cf95df0e3e0b0447e471f87be07941a0834d0e3e248c78f82bf057223c4b0388f68e3f176c00b80290e82168cab28c9b13f253642e0899f029a1c7a6aed491131935662cc956492231f348e9839f1bda0b044884d559d72534a6a8cf83034d353e8e98787074a54a48f490c09a9b235c6528a04926b0e6449a4d49858a53826a1c3c11a851a3e1ed868e9a87358c8f385e68b6f00a400b8145003e350c08a897d12da16dc1ce817712fe5a840ab91cf0f9635244c683ff0326405a6a4c96d13f225a468194d09a8722fc46b88c90b6e0e6449a88dc9a7f21fc43988891a7722a4417c3c12bd6552a2dbc5990bd2178c2ed85ed0b42137c2db850b09a620ba692c1e51a7234943a08d3b0b2257bc4b6898d07821ec499e833f1a0605440ab89690fae25fa69dc8bf119223ac6b18399069e583415f82b910aa230c45991e31171349669c85db0bda13a43688029002e051469288bf0d823f92692cd3b12da4f043c28787239e1f34b50897f1a4a4a6c4b44d25878227e4692898d067e0ffa69dc6c10bb617b427486d11fc934e643f95ef10e534d6281906b211614947f74d319ffe3ff48634d2d82de1f5a692c1e525161f5a690c1e503d237c40e9923512d1346e240944a9a1f21b4a904d0b874657b2683c4670a6d34162d296229a07340c1a283411111340e43f834912d933f600b802903d2078c18082ff0d9a051a67cc1e503d21bb419a4cf7925e21ec08a88b299db19bc6704ce9831a3c0a670c27504e240a22f5c1ed0bd533562558efe99a707940f1901f045240ca18ec341063903461eb825b055606b41db8395059a0b3c45880c901a200b225ec4c50979333e31b937a8d070aac34182a4999b21644784663858e245438d8005120e198c1804ccbabe2074a663d4df0da133062c787528dc71b8c34496b4997b1d0464d4cb98a9616b2190c3211ac522c612d88b0996b096c91e88b1854a47f4458828099630da40d24cad8b461d141ea873a8f630e743d883fe995714346cf85089953473c8d94ca5878632861cc85972bd932763c391d30d6e47cc3914c9b8b36561264bc4d30b7d31f6229814298234cd4914847684fb09e413e839497bb00d42238e42813f168c3484099813e02640164b8f84664c925c2c03d081d2d2601b845300be341257ac0af009a006250cc45728ad18b62ee835d058e177c2e9862c93f31b9c67e49d384b6483c1bb8282936318cc9d5497780f610c24b7c5850b59259e42a885f239e1d8c0ea88518d6e214464f49578b424862432c86529b124fe32c890f8166122200cc01923ad22de00c95c8905f0064b38481b80324f2a40cc01923d5204600c961a8f83006472b47a3803239b2095c01902551b1600c86c48d8f006436347758032381a3aec0192a291bc600c8e4a84c7006413146eb803249ba36ac0190de11b0e00c8c9a8d0700647424663803220ba316c0190dd504e600c81388be3006491f45ef8032551a2a9c0191bb514d600c92d48a2300642f7402d803200b2242c4531e550e3692c85dd09110e1e2d286e50e6d0b6e25584af1f3d0a2603a939c84ef014ca0041f583ea3bfc21e8efc83eb115c225905683e71034ad0840e83e316243ae406b89b2163caaf406780961062000c0010a22019c002824b04823762000c1f10d66000202cc03500ba023a000c019051201ac13b81f103ca144403380050e3a15f438d85730ad6))) (q (ReplayFast.packedGroup 6 0xbbc45943078b421a3a177c3df05ba0d7419f839d002e00a400f8147055e1ae41788709114e3b7476f83bb24010abe1ef82dd03d2078c1838377055e0f7c17782dc803f0f7c16e85a1003e166426f86cd23aa491429d456d8d7221ca199c2fb004a22cc1ef82dd0dca1bfc177c33f06660bbc160892285df0cfc1e186f507fe22241d982ef0f9a5ae48e991ef12850cce45486f507660cca17dc02507be0b741b480bb91660f7c16e85a105f60f7c05d882a85f71d04372868e855f1d041564159873a1f44aef402582b2168c45983df002e00a40f481e305ba1d049fb82af0e760bec012833f0dfe53640a3830707660e7441a8332804b00a400f81590e82168c9fb817f05f60f7c16e85e90bb633f41d9866f00490cce15f887a804b178c00b801f0052078c01294d90b7e051c06984d325f248e4447889f10f6108c47c42fb82b21d042d188b3055e00a400f93f702fe1c6419983df05ba0da42f185db0b7e06a40d282fb0b8a1c5a199d2010ada337a157c3df05ba0ddc157836910550abe1bb83df05ba1d042d18017005207a40f18cfd055e1bfc18394d9028d0abe3a085a30d1d05661ef82dd02b20cfc1578cfd01770ecc1bb81e503ce02ecaff82a6855f056419f83df05ba22cc15782bf117e20aa157c8b302b20f0c19f83df05ba007c014833302fe069419f882b06ee07940f3810d0d6e1e148e18cfb055e562c4a8482b83d2078c180882b05fd0cce1e18597073a07940f4930906660ddc3699338866707940f481e311710566459833302b122fe1d9894c86670e741e08333117e0544665433387be0b741b48332917f078c1ef82dd06d20e740f293932d2e1ae445348b986720cd40a8837703a60bfc3c9810d29750cce2f185ed0df2414c82483df05ba007c0f188b9141e146c91c904482b30f7c16e85e303ca007c01485ed03d2056437c835d19fa0ddc0bb833291730f0c1ce8597117d05661ef82dd117222cc46183b307be056416e46f587861bd246bc1e903c6235a0acc1e903c60f0437a8a0f135a22a40ac933d11af043408b83070d9a2812461c3df05ba22e4459839d11860f0446b894d0576248a46bc3e30f96470c6bf859f11051bd61ce81e903c6165c45386f50f61230e1ef82dd117222cc1ce89a5141e583444f48bf914e51743d848b983ca0d7469c833889fb54340e942b5869238a20ebc1d7118613f41cf81e324da22fc1a088af077a079415a88b919960f8c0a881630f9623748e791c31a0a1ccc47544fd91ae07a40f184fd0d721b0445f836906020ecc48644fd91ae163c27e48b3858222ba27ec1d711860ef427e8347115d13f61cf91f70e45075e1cf83df078213f447281d7121913f60f283631a5a23741e0839f03c613f446b926d117e22cc0a88928916716240f281e906664bbc1bb83d9117222cc4758d110cbe58ba494c3c119960d3445748b383ca07a497788b905625a0c459471f8b120f040f281e90b5a386c410815123a60cccb1783770cbe5a0a27ec58903ca07a40f185430b5a386c410815123a60ccc3918d6306ee1ae418088be83af07941b18d2d11ba07a40f182dd0766267493682ff060223ac46b810d0d72163c26c872310aa216c8e791c30ffa1cac27e86d30a3e1c7c0eb80df1171243645982bb115d242e33b859929b909d66708f7704ea09cc7b748f7858a0b8a468c5892571229e9e783e291130e749e193c08e6751ec399958690e70434b5c4835abbe1f2c3e691cf0f0e4f0494d899e8fcf15444b745eb8752437a05dc0bb12520afc4a940bb85660ae449c4087810e0d9c1f780bb06ee021c0f481e306ce0c041e981e50e0e216441a82b311ed172e1d4866709a2329a129c68501be55ea043c0bb07a60f54043894d125e24a41d2958b10ce474c6f6893c810f02ec04383d304a60acc4a7425381760f4c1e883d50776172c1d489ad12c60b142ae82532561172e05d83d307a2172c15989508b9755b42ae4087810e02ec1e989470566257a05dc0bb06fe0fb42f580bb0bd2176c386866f0b9517ae05d837f07cd172e0f281e31b864aac6d1827311e10f961b383e6817717ac33387e703ce007c01481e901760d948de83ad10f624cc1ca81750b9502ee3f381e703d20f941ca80bb07d90f961f283b1002e00a4a84814519ee3f423f3c5eb07ce0e5c1d683b10fce24bc41a83ef116607940f481e30e8e1d0c3808947129a0cd449983c90b2e358443388210e5e1a5c2d7483583ca078c66647e78cce17aa05dc70d017517ae01785eb240106fe0df89c48bd717ac3f385e90bb60794114866f20751f9e0f185e90bb619bc81445eb91e20ec41cb88af121a165c2f485db03c633b40de41f583ce07a41d796832cf60e520dfc23f04523cba043c2dd0e8e06fc2f185db03ca005c00f81e309ee028c043859b29b6106c91c81f50ca23594485408785ba13dc3f381bf0bb6005c01485ed03c6051441a86d1010e21fc43d889b0bd621da41ac4f70bb6005c2cc94df0ade1d5620d850a810f00a400b81450bb617b43688755010e25ca27bc4d325c1021e2ed8017003e10e404380a3083a13da3aac5db0bda1b4448b88fd0eaa229a3f3c2dd0e6f0ebc2dbc5e90bb620d216ec1bf002e00a416e896d111216dc2cc9565139e57fc33e87372a3e0514464811513b11cde2f485db127219bc33390988b6f) (q (ReplayFast.packedGroup 6 0x230e03b807b0a0522fe0c8818b1f9e2bd47fb46e18dc20b3c19b48b383ee53ca250c66b0941226e3888f3b0e2d211622b88448e630054008817a8cc70124a1544fd835e17bcb55435587ae571412d82a5042e225444d88b32d560e541d7839701a248f4331867906aa2cbc54e84fd0dea2d4486f8b4a89fb2d4c9838b5309fa28d41e78151066e1b4c39888670f0e4e7c35b44fd879e165c08a96b7267a509c5a7435587ae571412d82a5042e225444d88b32d560e541cb80d1247a198c1aa88bf1dc6230c37a83c1167213f466548c38b2e22348d948bf87821bd43738aa7066e162445cc88d25150d561eb95c504b60a9410b8895113622ccb558395072e03441aa8aa9242a21546f68aa086ab0f5cae2825b054a48f43318217112a19e445c83c106164c1cac3921510da57ac3c287cb0f3223ec47f8c9f0d6e0ffca3d80a701fa00e40c2835500c64efa45cc59707820f5cae2825b054a085c45996ab247a198c10c8b3b1a1628fc077920d2416026c341898b050922ce1eb95c504b60a9410b8895113617bc0d78395075e0e5c05c80d1247a198c45983c1117219945998aa10b2e57bc6858b5f147204a40b381a4917322cc1e083d7102e2a8454d8ded10aa2184b1987d11552179c50d816719d522ce5a58a9d1153199440b489f8b2619944d5872491370f5c12d82a5265248f217ec2fd204522561eb8379059a0b3c2f78cb48cc70ecc331488f814206a2439c5a510e522363c991cf23a6207c444d62f0d4a16ba441c39d0f961f348e787872366061c0dd429b87b20a6a363c35d0d8d21fe679951c84fb001413e487b8b22249213bc00504ed1e8602f87a090ef0d14af1487382de585a438c005289d213e002942e906b0014a00482b80be2e3a3e7c3631a590fa61d783e8804f0f44013473786ba275a131c38304c51c7e03d8e7c8dff0014a0846f58e8227e2375c60d2ab90dfe1bf8906852f11ac9cb4295852e0a52363c3d70d8d1afe10493ec8d7b0e04b4642e7800a0b9a347c35d0dd517b601d8dde8bb7090c65b42ed800a0bb22e8c3692c7d17161b195e88b6f0d848df42638722098a0fac3d50e860ab20ebd26d1a6623a205dc9f10b5900a6740881e803f0b340b392ee802f171439b80290b8a075c0f181e707fa16dc1d980bb057216dc1d981e303ce0ff400f88b312be176c00b895083af00a44a982b7121100a62e2802903ae17440f181e707fa232414291bb0172327c3c788611375075e2e281e5109e07d438c95fe805317140eb80288bc73acc3e6402983ce078c1fe88b303c60e7401495df1d721f32014c1e303ce0ff4160887706920d3c481802911f9075e2e285e303c6079c1fe81d68bd30f6c1ca45e383c6079c0f28eb90b6e1e4c1bb96130549176e1ce89b48ba317a42ed866c87fb0edc1fe45c5810e24e416088f08a3300ec95192a6891b0b14b1e4291a07a3e441488f84860f07940f18307066741041149030862708a41209104860f0c1c0f281e30e1a4aaa183c1e503c6334c11e82fb84624072178c313238d07d61e981f485df1e1c4108d1c85bb168c39e42af89ce5332137c3632a6907a633f930682bb3594386897a817702ec4b641598d7e1af42e8402987660d7467e402587560d1c1f140179166162c05d826f01760094459839d03ca078c0ac81e90782005c69688a91ac21f340ae40178782137c1ce801700520cfc1b183e3114e051445487cb0d7247542b28d2283d334141ec815119f20cfc0ecc3c1199505660f281e902b21b9c1ec964506c60cd20acc8b301760e741e0815911520d8c0ec83e3069a248a0ecc3c10b160e740f187cb0f9a1f3c8e7878723a61fcc8d981d5236a47a42d7815101aa043425f8d5082b302ec45983c1003e0e741ef81e302ba1f340ac83630e92353a0aed5eb0e5e162c1ce83e32a52208434f85ae82b3162c3e687cf0f0e474c3f99405193e16bc96b889481770094274801f1166261c15780bb103e20848e7878723a646d4468810d0d720bbc4bf81592d4221fa0acc87103b206041e081d52366018c0ae885081770abc27482dd01761ae4750815911a10b760f28017005204340a291b506c61e1469691cf238625fc1e091b31a42339428f83d90e56263205dc2af0b160e7405d81bd0f0a1e3c8e7886105de58044bf8ce50b5e25e48d9848d0a321de205dc39d05ba1e3c43080ba85df137c8ea86ed0aca223429d42dd855e13a41ce91b50176056643881e503b221548e7815903020d8c696897f078207548d9806302ba259a0acc855239e218443f8159030a46ca157c969055e0d1c47e42af92f20e7450494d08177162c2d792d712f100962ed85ed0da222cc0128029002e053405d897d073a07940f183c11f360f8c19f88fd046208f415d8347216a3f4c497896909ea1c7a05dc029002e0534af780bb0b16226c137c3c11a1502eeaf780bb122e0d34137834d03c608a480f426f83ca078c8558fd521e102eeaf7858b073a078c19f8363133e0ef4a6882c50f52438c3e587c304de35544a14025803e22cc4c395ef13fd007e01280bb05f6009445983df05de1b4c16e835d05e2220c1de83df05ba0d7419f839d002e00a400f88a7028e1ae415742f185de1b4c17d802511660f7c16e835d067e005c014801f028e0abc35c82f10e123a8437a830711ad0bbe19982fb004a) (ReplayFast.packedGroup 6 0x41fc20f84e908724cd47fb853d0a0608fc0c5805916c21dac92d84c30aa9076e30180351b620b64121947080cb00cc0ed843900ca40fc12290730c462554852908b08e240bc1238bfd104a06540c5883120a63fdc956807d065249ac939406580ca1db441b823b03b610e40198955214a17d4a3f406583b610e4032892b205d019603281eb0065019611d81db20a60e2c21c806501210e2e31281db08720e2c01945f39b6a422a283d02f101e0a22238c245006618643d79053049a422c839862303b610e4019819501220e2e3b68955106e4f24852424f95ea3de2122c50703b7076c19f86470066477438941db8066414c0ed81eb205d076e829803b207e0914786838b03b600cc845824f1aae3fda1c5c18117fa0d8c4069072849f11840c58a36848b00cc3268239807640fa0edc03303b6414c0f5902f048e08bc786864d207d07ae30c87ae83b700cc02a824f048a08e4786902f207e198c30c9459027608120d9c40b20fd015e359903e807f1a8483f40338066015c84a803f08e210da01fc1b324d240ba019c03f1f26015c0199073212a0e2c0f581da871710dc84a40339e1a015c84a824d07163f3c0198057212a5854845438b80ae42540d9902f0d3a428430c85f30715076e231930c836700fc7c9805703b617e484e8f0d212a06cc839844d0d4e018483f8da5093303a47bc41b3807640fc84a81b30c8a0a8499f41dba12a02261448cc5086d00fe24c803f1e1a119c23881da807f126421c8089205e015c84a82411f9e00fca2d85ff0ed2427493386111026099c90b81b28bff015c2fcc6a321291266044902f00ae42542fc8f0d00b61a8c84e91ed1ef2369424c869d089a004485092c120e517e602584988aff1acc83944998d464db484e42898d4642720f7d095051207ae31e81b28113015c84a92690112141c83940898c321a8c25b849880af3f3c044907308ca20e47868033288640fc01d8233205e015c90d945900fe13a47fb818301fa07ac3b4877b270e559a044c0891f2615fc0f7907e8aff0224205408f811e07be305846f26f212dc85041dba0e6023e256907e81133f3c044807700de01ec03c8ff71e1a41cc81f81830066422c461844b011e1f8420840898112422a05fc6992139022690d808920e5023e02f808a8113022481781db1e1a3734438903f04663f3c0c8803300be02fca57844b1fee145404787670d2635b4605933683b720e483984730c16076c9bc90a0811b1b3438840899f9e023483f9451286a3de4839908b011203ac786408984e200fc11f819100c2375c04490a50ed2499c0f7870b20a502367e7803b011a40fa28cc8532141023601f860b2116023421c847308ca3c34839819100c212ac1938499a1420e2e426909c811b422c0468f0d1072214c4899072811b12fc01f8085047e11740c880f9012247b43b4909d24ce2daa032c195211500ee01d9073011a3c3403290651072425421b808d1e1a00ec839806520ca20e41c5406580ca126483f406580ca3e4c0468f0d007641cc34f90a1290a11b4241449980ca3e4c0468f0d007641cca1a838b852e42540d9c69d214101960468f0d007641cc03a806520fe1a9c425909480cb0234786806501da3de2032c0650c0a0234786803b20e608a413894ad014e1e7428c8693092a4c9483f829721410236046906500da126484a808d20ca181401a805f007641cc114838b1f2650d483f81b316924afc850849304ce4dbc84e4499811a419401d90730d4615fc34e909d051a359c850408d80be00ec83982290932425404693251a8242847c994850a0f118c21bc6a720fd023601a87ab0d26499c046843716d610e47bc91ed2139126601a805f007641cc11484650932141c7c9828f28b61da43b392670d262dac108909d0b8647b4a128f788a0f00ec83994850366428224cc03b20e612647c9943520fe11748454499810a0354845845d20fe5144077438b851e08a424c8b6b07164274133857f0a0e42522bfc05f0452116454686930119141e9b790a100da06ca24cc7a50eda516c036c457211500ee036803b1e1a112c8454491887a422a134c6a50e4901b60368f0d007709a401d907e80db1244318806d006a141c83f84991ef217b42bf85ff03660a3484e90d32141141e01a84910c6201b411484ab214224ac31987690ece499c3498b6b04224274146933e893300d4248822928a2419430284990f3a2dac9538d132139126631886931b0a20aa248c06d212a17e446484911e1a1a9c2f6850720fd124684a88c90d3a08a4134907f11ae10dc3ce87a50d461a4c95687dd213a35042088cc520ca339c40e8499092212f426c87b29193232484a48d7a12a141c464c4492115141e7bc806d0452141c786808d0d2634f4415c0e91f25023601a87670119141e2fc822927a21a4c0738d411f25120e353909484d312b47c9826901ce3de2134c4ab21421a9c84a863304521a9484e90a90cae1c1c28390a50f3a512201dc631045203b40758f791f2609c401d8d8521ee1eac83292671a5e204c84a41db895612dc83f80eb1f2503ee29e850316b102b611f803503b63e4c05780b903ca01e401685f115ea03ec7128ff720ca01741f984530c0a023495f876904d248ac3a793411aee120c056858d211613ac2b141b392564b0c4154143828606cc7bc8af51f9d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12b428b84a91f26039c7bc8495018606dc0da877110be09a202ed28700ba016478693ef20e6529c0f1805b006640fc018906520a601b428a853d08221f8c3f2922b24b601bc7e7946b020242942f7860109e202065c28f7880df13cc2ac406da0a60164786847520fe016c018906500c23f3c020819301124294265921c80c3414c019903f00b23c349f790730c62016c018906528d642942788cd71aa63fda02ec0591e1a11d483f93ef20e601bc205405b80b23c3401890650872422c21e862720e501660408033207e00c4832803700b2016c3d6876d0be5016e019903f0062419401b805b00c21f7a02dc05b205e00cc81f823700be00c4832803700ba41cc0458ff700fe422c9318d5f20fe429404785c30bfa0844036909c811f00c4832840d1b0e124c24a8fcf213a081c7bc408b80ba41cc019903f046e017c0189065006e0c449c185c7041e18ac206828d2142434c84e849320fe50d42af8f9280bb00cc81f803120ca00dc02e87e900c31dbc2f9405d806640fc11b9337061a35b4146881500b640bc208805d00c2427202ec05f0062419401b81dd0bfa3db420684d90b1a120402e87c50ed21d7c6da852a80db0a34030c033207e434c9b2405d89023fdc0f1803120ca0fcc26c84070b1a1f143af852b1b0e3f3c02e80530e9e029406d80191f25017626d80ff197d016e019823880b300c403690648067024402c8f0d006241940198fcf008201747c9805b00c21f7c3b7806d0115018602e80591e1a00cc7e7863900624194030909d2756070c21c90530bb640bc40780ee80c3016478680331f9e00c483285fd28ee422a02ec05d01220164786803120ca00cc7e78041286a41cc220806101161da49158d5b011d017602c8f0d006241940198fcf1b9a41fc229805d20a6176c81780ad00f220d402780f8815b016407b405d80b23c3499a8ff700ba00c48328453012200cc7e7804101161da49158d5b0365024602c8f0d00663f3c0c7818320a64cd47fb4059806241940198fcf008218e46e686ff205e01647bc80911f2602b47c98f7920fe00c4832849504e23a643bb87d91b16113c84540ad88ea4eac84e80ad20e60a5c34c90a0815b00c48328491108d0246039863910a64284048907f08ea4eac05f4091895602b202cc0ed01ce3e4c039907f00b20244056c84b20e502467fb8063006241946e686ff205e181431c931d061600cc7e784210876422c281883e80b3011401890651b9a1bfc8178639263a01cc0198fcf266a414ca5190730876422c11e875a806700cc28a80591e1a21248458d530a050166048907f0062419401b845300b23fdc02e80ad205e511ca359053214a0624300808b0ed248ac2068493092a42744078f78815b01647fb809120fe02b4040c08120a502b601890650c0a01742298037048618ec63e87691ef248ac9338485254e4274133936f214212bc0189065006e18149538267090a42740268f93015e02b406940598066145431c807d00b248e483940599b9a01f413b902f266a414c124803120ca024483f845303ca01840a180591f250246019803120ca076c786809108d2422c839850300c24cd48298249108a023a048d08b03b63c3401890650066145421a9073088218e49d5909d03ca3734281933500fa414c13b8091049206548178f931a1a093a0edc0330a2a11d4424908b0a26140a0e1c03120ca1c2c8458d5f214906ce38590a4806700cc040c70d2151016606a808501ed00ce0408f9300b200cc7868091a0a609242bf8639275642740189065088200dca2d876924ce19ec25b902f29064282040c05900663c348298639006241946e6807910a609dc8508249205e020483f9435275641cc84e844100c218a433d92af0851020642990a1095615fa02cc0331e1a414c6e6843900b241cc040908b04ee0924817803120ca526c047d0a501131c1c854405980663c34030843920a600c48328dcd0492016403c885304ee428481786290c0a2f742f6849920fd01667c981b300663c3421c9053097e422c0ca80610062419401b84b30492286442287690ece42949159267255a51ac30f902f0b860c9c40e94ad09d607ca019c1e500e6011c93d80330a26040423a846d005a038483f840b20e500ce039927b0c724c741eb8dcd0dfe40bc023905303ca00c4832941d066e0b340168033087211d4236907f20e612b47c980af1ef208f429f4033808e07940398639263a0b34016927b1b9a1bfc817908b0062419407088950afe108421e853d16b230840f68bb080633734019805500623c3402c907301124254305847321164774852808f207e18e437f8dc50c9a01cc111931d205e41fc82980a30a26070cb5382d90886140c610408f80b200cc0449095211600c478684730a26140c29e8ff7007640bca23905304621afa044c03101123c32032d2f520e501660188f0d107207ba018c065212a076c7fb803120e601fc90d40318066019484a8059205e511c8298dcd00aa076c7fb884f207e08dc080908b032a078c225808f1f2601dc57a8f7900620244a5787670a2a1a4c99b830b02fd023e032808f2129076e0198065212a422c02c902f288e414c0ca808502a206a40ed853d0a06092451d41db8066019484a80552859016611c803300ca42548458055285a41cc4aa90a503b6414c305841b08de) (ReplayFast.packedGroup 6 0x164c4fb8897239a0354269890085130f041fc83f70ea6219c3c981d31be2054428f9559051222aa173c3c1073e0fe41fb859705ce1de43a987850f96219c3c986b72bbe074c086833f02a2147c0d2955911550b9e1e0828b142109ee1fc83f705b9093e127827b07160b9c18583dd2b320fac19389fa87d7166c1f983f907ee163c3e287fd09f613e408686c1236e0edc15f893087bb0fe41fb88d90b1e569433288d286170c2c27b88ca8617166c26993030b7e1d1c4e342e785ce134c18542e785ce237c92182bf12890e2e127838b0782165c1fc83f70ac61e6c3c781d5193e035405c84d3014203c21c5c4d30756165c1fc83f725c226f4aa18dec86af02840d343278b3601ba188c597061b164c469430b8b320fe41fb830b1a6e4dcc98288df1422165c16e430ba60a271a183c6652c01093e13d824f11410bd6332849a85cf0fcc1fa906b20b6118c982424f992e1d1c445824f11560f3c173828b87f20fdc3b895a510da1a64397424f8e820ab41ed824f10f909ee13d83f907ea0fdc145852902c6221437a88ab05ba0b9e2c9889685170fe41fb88010ebe1d4c43485832aca552c455427b84f60a2a16ec3cf0ee2343a145c3f907ea0fdc3e2875f0a5205440b18289814213dc0d48363120a0b044c9427b87f20fd42c1956509a602842df85b90ade165c2c9858f04f614a43af88692a9627da13dc15102c606a41b18709118a4c044d04277a9ce1f12134c3f907ea055c294424f849e037c1fc83f507ee1d4c2cb85930b7e12fc25d88d30ec221acac58c9b13ed093e06f83f507ee1fdc25d8247897e16fa122c3ad2591090e1fb83f90ea508ee1d58ca68473358c42f87f30fcd01861cf8e032571017602e8060846f1cc4a09422d84c202da115c22b1e6e08b485c422b845608dc78a422fa15a090c8744225805a05140a580c92c910846029956683970edc0e5420f9e6a08c47924207a0e2146c84341f987b6483a0f9c7430e7107be3a08400807f00fc0f78a25024229fa0f7c11502362bba01fcad114be045c60f4017802e00fa02cc01700b1079e00b84fc83cb005c57a4099802e0262068c01701a1078e00b862c83bb005c48a41db802e23ba00cc0170031070e00b88b6836f005c40d41b5802e20420d9c0170f4504ae00b812a8333005c362415d802e1b1a0a1c0170ee904e600b875c81ff005c34740fb802e1b5206dc0170d85030e00b8138817f005c2f740ad802e1442016c017005902961ed83d90441005e1838016810f1abc119823f1f29005e0f381e3002e021c4844017857e005a043c087014a0ebc4888283017222bc32f8816814b079c0f1936b010d02462b08091220608b47b24091848e08bc796408f87ba1f02045c4cb194d02263a0909e810305741f5406f89a64c0a036d0bf1e7a08b48774065870a15d439e406193063dc202ec91b1306125a02dc5892a0e358a02bc3b31e2d010e1ed82dc807f1b1401f404190ea1c347878233208100fe2ce85f123a900ee406969a806707e440c403180664254018906500761154845403ba11600cc84a869d21420a2401980310086010423d803b207e41947868037007e195c6b382a11f26516c3b4922b1abe4e14852403b8062419401f8033212a17dca3f80431e1a00c48328033212a422c01d902f03c6017c01f8831106e1a4c3b68d4126861e847c988bf1ef1010e0208033212a010c311907308d610da021c03f0062419401990950bee010c34e86a7214241fc14b80650062419401990950bee20cc915840f09d220c4956803f008211ac84590730dfa361c9bf90a51f9e3fdc0cc82f502021e9c8174043806241940199095007a3de40218506807f016c7868033212a017401f909d00c240fc0398057214200cc84a8dcd1b9e184c024966f040a262c4ac827904961914829907305ce0c9425b8e1f053a3e4a030c033046a425202bc033212a37346e7824d046a09041258f0d207e40bc829804912b2089201fc033212a00c4832824d046a09041258f0d207e40bc829803f1ef2211c34c85191f2500fe0208033212a37346e7827b044a428402b907308d600fa02bc4ab01da41fa020c0411e1a015c02dc033049a425202bc057106e1db4418869300b641cc018906500823c3401b8033212a516c7c99485261a428432287d3207d016e018906500823c3401b80332ba6425202bc03120ca00cc84a85f725ea192c8398033212a189402b4041a1160104019909500b641cc311803120ca03ec289828b1f9d0106019909500820176120902e8083016c020903f0066425401880490496414c84583f128261934281850f085614f463c405b8082015a02cc0470a2600b4082853a808300cc84a823500624194019909500823e4c2fb8d410d2620c4a3f4041808203ac83f4041890600ce019903f008200ec8174041a116016478693ef20e6529c0f1805b006640fc018906500823f3ca23946b00c2429428a853d0c0213c4208807102021f8c2f7922b0101010604480410c66428402c8f0d27de41cc02d803120ca13cc019903f0c624fd47fb805d20a601c408694a70dd60ecc85283030c020b241639481243d017602c8f0d27de41cc024941308ea0d5a020c0591e1a4fbc83994a704ce016c019903f00624194943847520fe0174a2383f11f9e42940208d5b0faa1f6495687770822)) (q (ReplayFast.packedGroup 6 0x272a0a0c1410172001c12788e707e60fe41fb80cf13e612142414141800e093c473859d028248944e541418782093c00389f3000e093c473859d028219ac0e589488283093c003859311ce05044c48135114a178c2f34277874a437a030c34100c109660998f332b06076c0b680950345093e2c483f907ee1de441442478616091c2c4824e848f0c2c12c8247000e282c1c5833f0e520fcc1fa82e7114a0f74500827713123ccc67995831cc619cc0ed905f20de10b496e43dd800e34dc5aa42e7800e0e2c173898906a2247a173c38b000e0ed417389cb06a6247a173c33f000e4b444f98961079a0b9a1c5c0070716272c3c696748717001c1f983f907ee0e2c1ee90d513e610d405c80cf09050f7696d838b800e04341c58a010b3a05044c483dd1a962524695902503da247a1eec3f320b50e2e1fc83f70b1e50841f983f90b1e13ea185c247000e0c2c1ee838b141607d44e543dd800e0e2c186c41113e50c2e003838b142d096612c83cf04b2001c47383f507ee19f4397886b0ec2132c25c4259848e237c476825903ea232a12cc8ed0782001c47383f507ee132c21585b107ba22ec40f80d507b648b425c82bf0cf248f445a4247848e001c473830b061a091e1238407248656ac12c8485800e16242c989f284b302e400383f307f20fdc12c4483929219ac3bc87eb094911c60b3816b03b510d60038435140216344f944358b0a161c4f44407848e001c1f983f907ee101c8f2958319e6160c05c82598ef21fac185894904b227ca203c38b000e280413b898887170fdc1fc858927c109de1f983f907ee163c3608276848f001c12388a50b12001c18588a486bf0ec4b0e430b87f20fdc9f0424f87ea0fdc33e84cb0fea12e2123c157049e091a12cc66b0949093e2c48406848f055c003848313e5090e1ae9438800f0d7c00382430616091c1278259071623b42cd94b7276e02e408689f707e60fe41fb84708717001c1238485049d001e121830b086a0964003835f0a8a279464d88ce8487090c1afc38b049e0c2c50884a70cf2091c12c83f907ea0fdc66087f70971090e18584910926125c12181571155090e127830b0922124c24b8163135e0f440a882590b2210d41af94b106f2090c19b449784b21644203449384b216441278243195912461278259000e15142a389e51122563437a89752cae265a242c4a7090a32b221ac747049d091e1278747048d0c460a895ca84871b4c121424f8622093c21a89d0890b19e4369848484d30fe41fb877884b30964188830b13a235644e14259861609a412c849111da124caab88aa8927001c4f2838b142215342cb8157080d12462d194de890b0fe41fa83f7097256fc293424387f20fd41214259a5c212fc12c89e884d30c2c24282692b1e281a134c7471a6e0ec400383f507ee326c2df88ab13ca12fc2a68269100a1d8425d80df29ca2592242c30b0716563c508430b86160c4421ac007086a26da185c7470b7e12fc18544838b26101a185c3f507ee0c2a238c58d093e1e0c27d442b879610aa21ac3f507ee1324185438b88e20c4421a838a88e30c4421a89d1086a093e1888007136e0fcc1fc83f72aca160c4de84cd049d10d62d084350e8e56d221ac3f3000e10d43a3908d20ce55c49448419212e012c2308f0e886b120c2388007086a233a241c4c508e31d1c00383f3211a419cab884170ea227a430a8fd109ea429a203c3f907ea101a237d1d30f0e1adc2b691e0864f168499143118822001c188859b2a3e5594237832713ed11be15f893a864f1324193446b80021602193c3f507ee0c9a206c597081911a621784310ba6004420d4243848651a2233d42109f5104626283f307ee1042173c3f507ee13141739520886f0fe41fb94e91afd10d61f983f705e910ae06f83dc86230c44003842b0cca27541fc83f507ee13243a987f70d3212e2215c3f907ee5692214cded2c622152208c39f0b261994a9e440f858e0d6c6cd440d87860e7c3d8856d114d102e26294f6880f090c400852887d7134c98d43dd87ea0fdc92881d4864f0b9ca48430baa960b9e33e87f8800f134c00385be85170fe41fb85630f36074a037c67d260d001e3a380070e820c2c1ee806f11da0c341e0828a80df0f741cf83f907ee166c1738cc10486164c4f4832702ae01bc4f643278782332c1a48353069e0c9a173c3c10f261f340e99675031a06241f983f505cd0f764e8838b8716090c2c989bc8717219caa5432791fe34544cd430b87f20fdc2cb83ab0ef21d4c3c287cb10aa1e4c35b93bd1b1e1c8c94d810d0d720c2c1878157030a577c4e196b9138d0c3ea4481d307822742185c10d061652244c788d5135d0c2e1f983f5030e060c173d05b20d6119c78142dd8b3616e2144c65f2441001e00383f907ee134c98d84f7137a27442c982dc84b30fcc1fc83f70b26093e3bc87eb2a61001e00385bf07e60fd483a846320cd059633295a4801302840d1400787820e7c12784390b4e173c2e48741051214542ad8809100e1dfc421800711561b64018870300121e4c0e9800d82a2223a004d1d31bda27da003c39f0fde0f040068009000e173433e9491057e47ec983886704b20594187837485131d04127839f0872169c006800705ce0a242ad88a111be2844403867d2b321dfc8fd930713020d040b242898512) (q (ReplayFast.packedGroup 6 0x1e86609823918c1002e265800a8c6316545d5400b8a2a1e8431887b30b12002c3e2858910451f162c485af104e1f44b3a83531655002e52c83c32d2259842d7881f1042209c8e791d30fa2074c031800a8f6718c43d087b197c6065c5f54631857218c23d6c39d236a0614aef46318f4218c42c387ef18cd1e863d083c10f5a16242d7881f1042209c8e791d30fa2074c0a887b119de179c7058bdb0e6e2f3a3d8c5890b5e20848e98e0b14a91eb615c87a08f57097412f84888f4316243d08be314a216bc40f91cf25362f5c86f827706de2f2c0e981510e6d1e9e13b8a5c8f4b16242d7881f239e1df441091d30f1a4a6c3d1d56317291df653a929b1871003e3be800e8f431624318479d81ee41f480090348f2f161c318c3cb0c611e3653a84b314851e0e5d58aeb0e6a319a3bfc3b309591dee1838a1e8eef0cfc2564775822e30523b8c3ab2c991b2e27186cb01591dbe381853c8edb1c0c29d44ada3a612b2349c69321e608cc79f469384921a4a3b5c26f259d1da69409389065214f220fc04b083d12b6a8b84ac8ecf49a468c828287f71a441fd45278a4e40323b0c53505011d7e32b86330d190346420821701a11d7681b823120910bb617682808eb7181ca9947598712042c29a47578b4a4a923aaca8b2d76313a3a7c69d20f91d2e12e80b68e73012c023850a8e6301c403a95108dd31ba46444727850e184c33646fd8d324612374cc2d04722a2a34ac5670aca1ba2117c1ab12aa11ea115c695045608ba0bec17d1dce3bec0c98f0284cb174c13246ef8bbe194236ec3610e061b6693f9236829f1e4c8e7878723a6207c0a746d5a5d64de2363c3d304b60ebc91086130f7a19b2362c6c323161a748c846c38d321a8c8c646bf835e4972358d4c705091abe36487548d574df464c469584563ca2349c2311e611a3e79482311e6d184e1438613050119ee358950e8cc7085c0b987d68c9b299c325c277151518ee23084551e81180630090968c5b0eac316463181be597a316c8671efe21b2315c7e7244e33fa014c029237118a623b804b08f9189e265965a8c4b137c29b807f2645188e44c8acc8c3f120426184ba8c0b1bbc6b1449989321dca301c58b0b0a2b92300c43f20e917fe29d853702da4b022fed459050917e63c991cf0f9613ea2fbc04b26d917d68c78695232517ce2f985f5087e27222fad06d08b23bfa2f9d05720ba113477e45f1809601540d145e98e32096c2f445ef8cca58ba2f6d2690c163c422f1c5d3083d176e03b92448b9f19742e6c0b50911172673882808b8f5a9c35987ce8b870f0c40f8ecf104d163626187da8adb15b46cb457f8ace506a2b6d52d1d7d158e37d870306050ba600282e88ac314d405b455f8d66521490745578732155a2aac16d0aa9002e8e1872b239e46cc468962f2cea1aac2fd947d0015156e6308d6318251566105831a893b016c42a885d0fe21204ace849c8aab05a401643dd8796037c1ee454d85020a1430394c48a7f0d1447b452b803a00440a5452783063f6228cc2cd0679144e1ce839915a5144636e81428a0f0d74a0e44fd8b0e226225ec681097913ee1cf95292bbd0c7e18f886889f30e8c0de44f38bae4ea226dd3fd0a1d125e1b593a48927124c24b44b38b1216bc4019562895b1e1c8e044a98cca199c5dc44a78e3649e20acc10b0059001e0038158894b001c4284215800e0852007c007001d127e00387588933001c3a5400b800e002a24bc0070ff5124e003875680bb017448d44918b1e1b043934485a5322f9a241c3c702aa045c99e443783163fe221ad4670ea24a12216c5971b1d10ae1a9834f166d10463a19512880f0ec4a8143f987aa1d0cabb43f7858e3402167d1fd050222c4167827c87eb0ec4a8043f38e8654221f4c0d510810f7634284c329f10e2e34080df25321e5c25e432fa5e64a6a0bdc32f020e01f40bd423b84761a64b48431780523472187c063061b035c173c78723a60b9a185c3cb0996037c801408b8cce0ea404542e7800e0eac2cb86b7037a37b407e803928510a2e1e791cf23860c5c3e1427b8b2e1e1442a88c72c0109a640f8d1c849f0d9cb4742478f26219c39594890da6054401540c981424962003c24f000d026636688d4800f02642cb8007048e272c0648a1701320fdc1fc877110da556436985630f361de43e583ff04d20c3c19f896102a20c544d4941d123e0d344c44269800e091c4e580c9142e0f0c1fc83f70ee2158c436879b1a11091e00380c9142e02641fc83f70b2e09a43b8885510da55ac8f789a9129207361d794fe82830e740b18cca8193001c064830d1395032604c8597000e0fe41fb81f50e86282c3bc87530f0a1e4c6f89299135225841b083e9129216544f94099800e093c473824707f20fdc0a08a010b1e073450585450a8e2784452877910aa09ec50b84371ac626a44c48363058e0ed40999583034a06aca0381670192026213dc007049e239c0a08a01048e07345058547114a27bc4e583f707f2163c3bc88552c5e19944f941cd800e093c0a08a010b1e091c1fc83f7039a229413d8a1703ea272c1e0839f19820a2c3e6818d07c509ee1278007028228042c7827a839b001c12781411402163c1fc83f7039a569c4c441cd800e093c12c88e683970edc06781cc8283093c00389f30282239c2ce93b70822) (ReplayFast.packedGroup 6 0x120427d9297175513eeb2c8c6d09b23302101c587001609b4267820309f60ba42c3854b2d761e9227dc58704da133c101854b00ae1f92101c20318a50bae1018c3a85d30bb43f3426d876253fa121c00b032e090c2c3854b0b5a20848e988db13e9090e2c38c711606347440f8821239e1e1c94d8d8f18a646f4619421b8b0e086c0aa858c84372cd456d41e3879e27d202bc3cb13e9002e2c481e300ae132c121821b14ea002c1368a27035a59842d780d5104e1f4415f8a47044a0b3caa68a6b0de2155c530426d80ae090c10d8a75001646e40458821104e291c3e88863076613ec53041e38486015c54580570486086c53a85891131057613d839f1da60a2c1369600827b03fc1c9882280af1df402b824300160bac09e8589106104f609e83c10b120e7c0ae834f2bed057615f8b8a827b1bb41eb81ad076a0d740f182c709c6141c331933b015a05c40ae93eb027a00b4180826105d10bae005805705d6396c343868285d7002c02b877d0436090c12d80cf076e0a1c32f85a70e920bac1e0883485d7096c06783b7050e1a0c32b813f000a06b41eb86ed053e0e54907881d05d60c9438848359b820d4c414c34916811e861e082b48efb002c121821b00ae1e843be91cf10511e8637481ad01fe20743d048338b125aec61c4831a372209c15f87d1119a2e5a33ad6d12809015e02b8243017608561608aa081770e742c583c1042a16b405d86751c3520ae06a835480af086c1218ae30b16002c3158c610bc2319c2d286e50dd2189412d91b903ce20ac41080570f0e363c609482b95c61df43c9878710c6363c1d98c128dd3022c5d1421b8b12090c10d81f51a4e2a2a10dc00b07a6090c0fa85d910560ec4918889d0e1a0d9c3748b650fce086a415c1f515fa16248dc881f1042473c3c3929b280a313c6168361075a0fda10dc7fb102a086c36e4803900615723cbc797156920961838ace902709dc604478d8b0e16bc41091d309660c1c558464daaa2558a121c2430c9a07d426588130b0e16bc41091d30bde1e32409c00b0b0e090c32684cb0b5e20848e981f51cb61a1c3418813076617bc4124813899607d42c385af1042474c2f787a68c9b19341218587032e29f468e882123a617ba3f4c2c1147d193612187e90016093c32647e98996347440f800b1042474c8e1872b0da60f4cafe825b0fd222741b088128fd312cc3f4482590c6288a409d1c3239e52243998151246d1e962598b9e8d070edc06791fd0cda08961db825b019e184a09fc25b07f9014e1eb81ad076e096c06780ff07fa0b3c0e2800500a6038c35f8224825b04fc096829b81c2038c01642439a3a161c41091d30bde0a6c26788130f4a090c14d881300160edc12d80cf23fa184c40f91cf2536470c33686571cb6209214dcd1d05360f04121800b103e209c8e787d1236607542f3815101aa0b3c3768507094f0afc1608b08859f0f5c0d683b704b6033c167923c8537090c409800b032e347441091d3099606b42c384b3094e1eb45d583b506ba3c5cad6829b1cb5129e1eb81ad076e096c06784a723fa184c32f86830e4a03541b7965e903b0edc12d80cf1a2e0ff4a8c91fc8f5b12cc1cdc277170d090e409800b048620ac68e83c1103e208441391cf0f0e1f4494d91b30bce05443d6881d07360afc557439b8dda0e6ca0e482b9a3a20ac2f58ab0905720848e9830687370cfc1ae95df07362ab2411c35d03b9090e409800b04863474372800b1cb619e42d2881f0b0e132c3ce42438486347210ac39d10460854aef8785031a32a2121c587103e208441391cf0f0e1f4494d882b23661eb4121889915bd20ae40f91cf2536470c2c38243104b552c61f42438dda090a411d1b5073a08540c995de84870f5c40f8821104e473c8f187870fa2208c1e091b30bce05443d6824315ad208e3c38aeb1b1e218c1d98c1a903b0f042f3881b857e2ab2318c63115d5204e00583d310260ec444e94ff06ce1f9c0fa85871a3a207c41091cf23a64a6cab18d27173d1f9e12d87e6902b0ec48d792e303b50bb606782ec9027002c59a81f5102609a48e7929b102a0d84b1985eb157920562f58aae902707d41e9825b049e204c13b8ad6902757f4134481182aa0f1c3d9480986b25a3a403c0bf0c2520161c187e69003054499e47e78762033c1fe965121a91e5e6c78b8a80171e5c00585d906161f9a3fdce7525551fe65e78d8f158d1f9e0fa8bfa8f2f130c00581f50f2e161c2d78821103e470c8e787e70fc64a6caa58be08fcf002c0fa91d307a20d8444e87e70ff61fe23f3c3d106f20ebc90a87e68ff70b1c90a87e7095a2b323ced22d090212e4210853709ae1de23bdc77b25360c1c560429385261e723fcc30704ee2afa3fbc6b32cf91e7606a879c8feb4b0429b47f38c7e3a523cec28f0f391faeb5280ee8fd30c1c50e47e7959a23045c147e5ad762f823f1cd2714b119d60c286748ed313445764141878e050211bc19d046d08562c5888280d301a410a46c38ed24b3a17cc6a50d850ba617c82e88fc3150c4b7424587a209123efc54714250fe61d683f883c70f5c0f142eda74a096c1e996ab075e0bb23eec39d114d085631782148fb30eac7cd4025877a00923ebc59910c91f561e08e1a8d6b060435a41dd876607723e9c58b073a02ea3e2c4c3098e315a3d9c1152679)))) (q (q (ReplayFast.packedGroup 6 0x1994a3980db15121994021815d0436576c52b80930cfe2a520aec0db151228ac0ae82eb1529057606d8a2b15120c1c332881701722154711815d0716295a0aed22d239e036c02183af1512164c12d86c70c2603543368481098a1a1c25d877903a24a4c2908a9281b7010c06d867302ba1d1c18ecde3148d057602180db0ce61d1c7114093a13e024c85140db92d6036c545815d0fde29520aed51f144e25acaa98a8a81b71d1c4b595130cca427c04990a30d3e1a74840909709a60226303866d0bba4eaa021c08900860b0451e40438112057406d86f500850c5e07e84a480870c5c1cf951f144e165c02187250cbe0c7415c8a54863b547c5138a6b07b6168c3a095ad0e762a1c3698df102820c743c9833f2d3e298206dc15d0dea05740448593073e37b4021c2b9057e0b045178855239e010c5208df10e8256b45244043aa3e0e7c43087d12cea217c3b18855239e0fd40dd810d07b60cfc2d187412b5a010c39d868701b63b141fb95ef068222cc53643f794b637c453143f5944237c43a095ad14510f160d683b70bd10dfe3a095ac8113057453d8089144629d42c983ab060e217c3b181bb10ba1fc442a8665021a120426295370ef2100c26b84ed27aa29da044ca750cca547c339808886bf1b940f7415d82ba0d7c54a8a7d057e547c526435f82ba0d7c53d8a752a3e1934521435f82ba0ad4544951f062f0afc523415d862e05741af8a7514460c1c39a88551486470c8f1958b14a10d7e15a8359858228e215ac39f085105760ae82b514d20b0451942b5856a0c5e3f48a7c856b0ad451182eb8ee2552a15ac593073e3b4c2f7415d951229d45458a2714d6165c0ae83ab07864d4452382b91da62a1c52a962f0cbe0ad45309417017228e41a390e2856b57bc1a0840d15090a263338ab481f70f041cf82b480af0a242c4809900ae03ec65c881f239e152cb5088328513162404c805701f6002c6258c63073e0d2467a409981760fe404c40d18732076205dc057001605e404c80fb01a2152c1448157017624d4419428990f23032068cc4b18520e940aa834503b2318c05dc7431ff102362c4962e80af034405d808d013203ec0058d150e6e16240a8805718c632142a887d481a3026405d808d076a587205dc589001603ec04c808d01760d7c02bccb91042474c40f91cf011a03ecb5080570b520a2205dc35f18c630a42c483c12bea179a046c0fb0016162404680bb1972207c8e780d12d422b8a144c55d1745078e2128427092503462c4800b01f6023405d8cb910421e1c6c791d3103e473c06896010cce090c1d996a11745015eb50805717c50346b508c128177318c05d8af8811b162400580fb0132023406881e300ae202456341e3858e0d641d68cb91a022082068c589001603ec04c808d197220848e9878713ea015c1b787f901a206f405c855d0e4a0a243cb40d1813203ec2ae961f156902362c48af90c56321433a8c2906b21d0c373808c813303ec0058099191603442a08c6681a3002c07d8099191603442a585890ea9034600580fb0132322c2c48cb91042474c2ae8bbd075e162465c882123a6207c8e7854b02ae337402b966d06de2fec06a87250cbe218c1bf80d115f902662c481e301f6002c04c8c6305822d8204cc00b01f602641368c4b02f25aec0aa87db0aa24c1c34b8c851fe6596433940998b12078c2c480fb00162be41d5862b0176321463182eb1b1e1adc614810d01320d9c0bc92f885d71e143c3878f2386208443095871d9616ba121c35d07ed08e624a848f08cd065e3c281970f11086e1d894e484070b1412141978ffa122a07dca03062e08e407d81970b0e002c10d83b505d6152c2d6882123a60f14163835d0e6e080c4ce43c58b0e0fd210dc5870436152c2d6882123a627d41b7941523a61e1c2c381bd25ae1e3218bc317047303ec11c83c487eb5aec3d143c589961eb2175c5eb174d08e60cb86730e86388a10dcae70e6a2e9a07dc0fb04360c5c1fa800b019e385cb3b81ad032e08e4175825b07b6089434186f10bba391a175c5872d760baa121c3c504850fd607d821b062e0ecc2c3800b07ea08e4265854b0b6220842a596bb10c62b621fac5870ab208e218bc3f9032d086e07d800b043608e42c3854b2d76204a175c05717ad08e62c384c305d5086e10d8411032d08761d795028437065c20380fb0016065c10d85870a9616b441091d3103e473c02b877a84370f541fa821a81f7065c11c80fb0e32208a07dc239062e065c1ec871907660b1c0d6839504ba03ec1ae8737133a0bfc74a821d025503ee06783d90e320ecc16381ad072a097477081fb01f60d74a1c92751d2a087431f812b1d1a1cfa18bc317001613f42c385598a9616b441091d30b0e0c1c02b8ac289fb2cd45734317a37a08e60cb8587062e13f42ac82390a9616b440f91cf0b5316ac16742398016305c40e823918d115661db961c89fb002c2d484fd0b0e152c2d68559104116ae06a95cc8ab3474c2ac44fd8b0e0bbc27e4317801616a418b858704ee015c5e54317862e2f9a2d4d61f032d1566afc882489fb2b9c6c78c16832f13f40cb800b0ab116365e282bb16dd15662c385ab0a0f0b045b744fd89fa065a27dd2e72bba052a121c34b0ab1080e456807d25da50f20cbc00b0486065c1018c710a96161c26785a91042) (ReplayFast.packedGroup 6 0x56c52041f185a6035c1e9855d0cce21548e981f1239e470c12394890e56147ca188a6e8ed3015c005840f02bd12962528a788043015c0058021150d1cb69d680a28df3190c29e46cda63a0aa2126cef1049a4022189c313134d195633289e28967015c526805709662a2a311d25726f5111e223916a8a4f149c3664525a02614948b045cb848241e21d3c3a70b1606ea131d2f104c60aa22e1c5c30d321a748cc45c3a33e1a8c8cd4263854a4834905863d04c516c612d83b32b9d04ae09581c48b57175c2e986f88a972a2c2a58655149912b64408ef2894b29a49a88a7c893337c453444959486403c2678a74881f29ac9a88a8a862b015c68e8a8485970f5451840218bd62922006cafd0cfe0084983800d0ed1068679981332b06031406581db0aaa02540d0426f813616c2121c1e50351057e02b8a86829f0eac0a740d78616009205dc85510be473c3b181d30b561ada049c66707521252046c58b0796386cadd85ad00c6035c41091d323de0b9a012c025012602340af8bcb075e02ec9f28bc92a124d443a18bd4817700940af8bcb01762f420afc02505822c6a046c02516e60ea486f8bce804b024c01285891a4e02320adc243048d02360468cf3159a0eac24c408d811a0eac1b4815b02be437c5bd415f879e0da439a900f09a22fb44cc80a1021a20040d4415b9706172c8f78bf310be2d5c4cc408d82b604cc0af84cb0119057e5c185eb17f5056e0458aaa811b16242d7881f239e52240a88cb0804b0fe4049808d081e1ec41e0815b19e600941cf83b30b12169c3a4831502be0b2c600823b84761a7c35289a282bf09bc86f8bda82b7103c3d8839f0932024c046840f0f620f0467983150b4e1d24012839f06d2060476988d10d721c4438b86d305ee4c2c8e3834728fa056c0af88f50f0a129224cd0df17f500960128cf30766162442183150eee18b41218543104216bc137849918090c562c48622804b33cc2e183b306d218b43ec9675004a12b43c991b3062a1cb459545c3873e162456685c31da62222207c093011a103c422884301260234207883f073e162486f888d1be22fda41fc093011a103c41f8589111a46cc0a88d0505822c9241fc845107e210a422c3c10b1222e439b483f99e60e7c86f8ac70fb20094591440f99e62b0c1d590df17c5047e1e385890b5a386cadd882102be1e1c17380a7193d023604981d70126047c3d8858910a220fc20787e11042474c422808c907f16244288259109618b415f8b830476126634f9586823f075c24c83c10b12214408f840f107e150cb398736881f0afc5bf411f89320964207811e90a30afc5be411f873e162415f90df124e2aac08f8b748933022c5bb411fa372162c1e0881f1042473c3c391b303aa46d4b42806302b6047c24c484b9096188a41fc5431c36058c41f477787660f042c485ad0fa61ddc410431780c60c5c0dd484f814e0b9a425c58b0b0a2b2224cce99014e1262420c4cf1081211e6938bea817707d42ec8bd4813316146934093812602ec52740938132024a3f1c193031a4cf204cc0990b120fe43f1409380ae024a422c55d0d321a94b488b8290870b0458e483f907e2f5a420c1630fb520fe15f8b748a4f149c0c781891f7120ee42c93f10f8d1b3677a8f3f030a3bb22e8d0df148d152e2a5854315210b2e1b486cd0ba2542c38b87110596532241cc04d008e03ba00bc5a51cb61b943448625002d20de1e59504906b098c153427b8b2e09ec3d495d721c520ce1d88e7482b3026c0cf81589063059caee482589be347a411c363034d20760e981d51027036403182e690170e84b2747e78c761f9a404c015002205fa31dc8090c761032404c44f08b611747a24807a10a3c1c0c88fc88ffb01dc405832c8ff33f147d7818b1dcd1fa67ad90bb08923d323f3cf431eb1015602a841a8fcb004cb0547d5813a025c01647ad85822dc23d5c1e117d20adc5a847a5802205123d1c7ab0b011e5e0b58167017d1e3ea358205013606aa3c6c5d32416391a3c4c07d03511df6b52877c81b7036c92c477d81a6030c9204129859a04a4a92477ba7b60ffa260cafb09822bca3b8d2fd27e203ba3aacb39058a2d12078c4bf01e11cfe1b1934c8e770d8c0d4420b980e31541058b708dc320640938302867b4d8419e46c783da2d1233ac25b10fd198e33295488caf031c05f8555012a06a2315c34d165117be10881aa88e356ac09a8471034917a61ec96208b63025401644bda97e4fc40d5413781be12f2093c127026e00b22d5c151269116a637383db04b61b8419b814306f20b3440341e185820ae459441df83be07843e1455982c628822a8c3ab134515061d583a9143913f633f883a89db0ea42c989a289874e04ab1440b890219f420544bb873e227a24ac67f13450f361e6867f0902131406f94f68927278c3f8885d2c01123e247834724c9123e519834d14b5122e2cc850c88cf5844b3a4429817e0a12213c3ab19390fd61fa842e884b0d040a044118d3e4242206d1412302115c7ad43f7a4b24c34b3143f592ee036a0aeca2314ee048452e40db8c7a1acc1544093812628bc1608a5081270ae415b8a348087036c0218a4b057a28f2021c0930086036c1748a57056e28f2049c043075e036c5448a2b060e21548e18093152a53fcab58a708127010c3a180db1512)) (q (ReplayFast.packedGroup 6 0x15a007c05b07e6003a02dc08d0142003c04580ab00b6069c13491cf291203c60a8824680b7016c007808b1a6e047c6938bbc811b003c07885a7011a133c26a874321010236045800f00b634dc08f8ab5175a13442d7882123a6478435c836b0119069e13b8b9281e3022c007805b1a6e19cc08f85a7099613542d7907b103e078c8e783cf251e51ec33c80d501e219940d3411f8b16161c55a40f187a6495410c408d8e86226a030c0eb263d016e045805b01562e3400783a500c22edc1d8836b13de4b445e0964f16f90186045805b156e02ac5c683a50b12003c04685d9178207d45df80610a920b82046c00f06d6022c02d8589128202342d6811f16fa207c5cc95092c661d0c5e0405b8116016c1ab80f1001e0dac1d892d1064216141cdc3a50cc50c861908b7a86af022c02d800f01e227bc2c28bbd03c6358c267849c81e302ac00789ef17260ec41b592d1171602661ee802480b7022c04c95ef001e0d5c0fa808b01320dac0788ab900b601ac268810d13322aca1abc08b013257bc55e95511ac50bbe1bd94e2813302ac007809907e62e4a16bd0830d464212121c243035503ce0508243133103c62a18d6310aa470c1f980f280c302841b58061133206a4086815102ce053402681bb0f0a1e1c8e7882103a216bc06a80f0848f0dac0d4421986d64b42030c36b13320284b2a81a9020205fa007c00f00c22e8c055839a80c317ac03041c9879e56ec28f91c681931f3cb53873f00e61dac10c80c880730e840f6803880c3003c15e8b4a801f280c16b800f057e02ac5c58589048e02840e48bb70d82018439f8b96848f02ac15f8b8b001e09ec5d68247176d0b5e50182d685c3018c5d742d781560e7c15f800f17162ee42778063172e05ac5db41c9826a365c0e49367082603142aa41c9826a137c0e49367034a068c1bc80c5012a056213dc13509be12549b342479ac6153c313885e801304d46cb936700a203142b68555001105ae1b1847080c724643f0403986860b82007c16b0b1600e400780d50156132cb2f85af0eca0f3c1e3881f1042018c9168787074e091c2ca86e8848f2e8c5ca84810c3e21cc3a98521174d06f601294ed17c905ae29480398072003c06a816a834f2dec2638bac82d7162c26596608253059c0944123877a09ea031c24705de319a007c063001e02ac09188c10dd1048e1cd8ba281fb0d8c0b581a680c714a4007c1bd09d2060401c858b057e003c1ce858b0156169c8dc881f1042209c8e787870fa246cc8da96852bbe054408682d701720cfc1ab84d50996018a007c0ab1716133c68e9661103e20848e78787001e46ca079d54b1605018e81193f101e500e61608498801f018c055881b125a46d4b42803901fa048c053800e898f0f2c06f84c72cbd0c5e0148024837b0c5c0de808b174906f618b86030a3a06f4294c08b1561147618b851d0c0616b44108cd91749147618b8603015616b441091d30f0e1474a76855d170d147618b8ab115ca200c4b744f98bf24a6213dc39d058a09ea277c3410f210c5e27784f9057e0c5c1608b1289f313e42c580ab057e2e340ded1b9037a208227cc39d0b160f043e98e1b0b5a0cfc0a888210f0e4e7c0dd44ef89de0afc55b85850c0913be055881a874f0e9c5d294ed170d0e9e2ca83a718c2048460944e38f0e265427c4499857e2a5a24ac1350b3a4c0428586c926b50f2680a91870a3a45a218fc4bf01ed09ee1a0827a862f53b43c388210b0a46e2035c54300d508ee18f8d7e81af0b4c06b40ab85a602ac06b41d78792102a099c85510be473c3b181d30197473c0ea81df062d02ae01081d7004202ac1b48133076a560c06280cb0f9256c440c41e38cca2ef2055c08b0042078c055808b0b1200841d584950226126411d8bc089330f042c4862d0fb2153c0de967510420cfc2d786a50d3e580439780bb01422ed224ac0ab0116162401095811a4e2eaa055c08b004202ac0f1d5811562053e1608a968157022c2c482d3004206041d580ab0782044c0a78941111a46cc0ea96d1062d053e01083690782053c2a1854f236605440de88210b5e12645d886a5014202ecb0041bd87561e1c8e992f70375044e1e083ab0b5a597470d882100c61e1c258884f037902ae0458021015656045d283690a86153c5d38495174102ae1d5808b0b1200842d6881f10421ffc3c391d3037606f43918725021a00e42fd9581126e2e942718661023e044c35d84ef174e2e5466087370156078a271c36909c61b9472d86890d0e050c36594530e2512ce0508cf10176556a252c72b29121ccc36987f689330da43728e5b092a14f434484330351078e0a881e30a51125627186e51cb63aac0a1440f901a4b4c31c847c862b203437c92d2848f18c4633402180420b4c06b813d048d0b1e1a38466848f103c01082d301ae015c1d984950b12132c2d7881f1042473c1238683078a177434386bc848f474c00582c7048e46cc6f883150ab11256207805700161da450184a4881f0b4c12780d6862b0c1c53542c790c628a2123c4991446218c3c941f185822a7a0adc2c1154500860108057092a0e7c15f85d080430fe40ad8d4500420b4c06b83d306ce015c2a5935103e20b1c90a881f0fc20c520f8c40f0bd629020adc05707f2002c0ad84b3099e2a2a0adc3ad0a8207c45248a1d26a2) (q (ReplayFast.packedGroup 6 0x1e1c35b811d05aa1f0c05480c10ee60ae43a641298016056c094821482cb1f2c3e691cf1039058640981d28253002c0ad812905822a9a094c15b06c604a4373816103aa0f640b2834d2a520d543c9961282cb0d8c1cf816483ab0afc00582c1162d0586005815b04ee058415c8aca82c3099c15c800b0782300c4ae862b073e0764af081610f961f3417391cf01b2075213bc00b057e0ae45c0421585822ce20b2c1d90622119a0adc1292aca1bd43a085990b7e134c123815b02ca0854af790751852108c60e4215984e32142128c4882cb056c09487412aca16642c185bf09a6091c25f8481042a19940b2908d09d6126a10ac21505822d9a10ac48102ca41d428b908c82b704a43a095650b3216fc269824702b6085457c415b825255942cc858302b609dc24084d902c9085657682ab15ed04a615f82150252141c41782c1166d0c765f9838b18ed091ea598431276a59540d141b581da5622094c129036a0b0458c41b5842a04a40da8247063a0b045b2431d884a0f04705866510aa1ea48e7833f069a07544158b46848f06d416084f9165506d61608b3a82530854094882f094d04a64179351073a0f0c0c08129036a13642c8824705822cca123c665090256920dac1b5184d04a61ce82b9078606042748357025230340dac597063904a61b183d7025247241238217002606d21abc39d179e165c099c1331c1509de1608aa4842b0854705885523860b04a488aa8836b026c0da424784b60a6c12380bf04ee00b2190c07b27ad0c760998306862f0f5c91e430d853603da185c7e70c760c2c206845322910c2e22f9688824b04940b481a285d3546c9fd42e580161b7a155c4230a8a45c2149d5f90ab509de1eb80b7054a0aac32e8c90848f0f5c10b9361271908660058b4516e2130c5b141c9a93a565418d41b9801606e20dec6670cca2e8a0dcc6c71739057e168964281fb470c8e783cf28f65224ac3872b03be0c5a065c3b723f902660e5812d059d0236278905081174bf4a5f81c680c70e840f6835105c9015e0ae87750053045408d8ae4804b4ed4218802180f603ba007c4952b550036a4685088017003402b800b001e057c010827714c5003e007808b00ae0034010802514c2018c54287430052289cb2c8673063900a602b800d004a0234045830b14aa091c2d7900f10423eac5234025801a0084007808b00ae09dc68e90df103e0dbc8e781d31be205445068a5a801f003400580570042003c0148a62801f00340108057011a022c00783d3004a298453388411a3a296c40f83612aa9009602b800d0c96022c00780250762047ca7f82e90195009602b800d04ee1784513400f801a008402b800f14c20264533400f80ae0034325800d00ae009404580fd001e06e413687688373003402b83dd004903f60068057011a0f74449867f2b16024c983886702c20c340e440cb81160cfc02b800d0196293415e922e8197015c2468a33057a2902045c057001a008404587a714e9022e006808b0042015c5018a608117003402b827706b100a613b815e804b09dc52a400f944e287c1ee8a2c801b003c01483af06d60f9c1dd800d0b16009405089b9035204340a881d30f26473c3c3881f03720d6c2d740258052003c1d7836b07ce0eec2d38219015600342c584d5099616bcb2f8293104203542718024805300342c5808b099616bc41091d30196003c014886307660c1c2ad40cb801e00a4006858b099616bc410878723a6218c75c86b723c20ecc08686b909b500a601484cb001a022c2c585af103e20848e78787037900a6065832109960034050808b0b16003c2d7881f1042473c3c391d30d6e327c8f0810d01721ae4b4c850f082600a407e83570fb637c40a88d0509090d5e1858bd681fb04a441180fd02a200b429a81d101aa02da190c08b001a162c1e787290641032e045800d0b161f142d7881f1042473c3c380cb037b4a640de40cb801a162c04587c50b5e20848e98787001e0eac8f087250d6e327c35c865f021a02e428792690509022e265800d0b16022c0c080ca82271aac37786d0819716bc4108787236a207c8e791b323a60f041ce858b06ae478408984f50195044e2c58112873715dc2b486af2d310d6e05c84bf01f10d5e1d188211bfe209a014c02917d50c86265928f0d0a211a149c2932cbd0c5e25a80dd01b21de424f85230d5a137209bc0ef050a026c102406b86b60772006c06b001e003406bccf306d6201444e400d801a035c09b806b07e6161c06b831707362b32006c06b06d60fcc190858900190c8618b8ac681af0c5c01280d7056e2a6a18bc00f092e01ae00783a7019e352c6798675076e071492185670aca160c0868321062e09dc0354321874e003c0678d4b0b06490c33a83570b4e11c4267966101aa0c82238c2b90c0a2fd21d3c3a708e209dc5714471874e003c567847115c6161c2678d1d10421fb486f866506de597c06a80d70766096caa6802f0de2278c05c861288e30e9c2ec8aea874f280c10a435785720092035c55b17c6318442a806b239e470c631958b18ce1b9429d8151106d04deafc8855245a04da190c0ef110e03d211dc6d704750b861eb959e84d3163caa040538cea014a0afc00b02bd091e2658042834f03342d8411f87624b42055c3af27c902362c4804280b700945e940578302) (ReplayFast.packedGroup 6 0x18ec29486218c4247ba350c3610d41207e45680a28d431a84968837b29c603541eb8379066e054440e83ef0e8e1a849d2881f03e60e9a40fd1bd274a0f5c44e82bd069a0fcc24c481daaf2552a1e7c3cf26791a8635083ee90374c1c1d34819857a156a401c2bd0c751a863a386a08ee3199c70946a187ae4b441d7889d0d2e4b441d786730cc246f41eb8379066a0a843b886a08483090411e824b21ad1a86814823d20990906894824121791a6e1eb95228d2f138c24a873509090d3627184f5092a527c277433d87ae0cf202bc4eb00b60d34211402980ae00a456745f58d4217d434b869b235120060c990448fff4e3c2dd47f986920d3c30147f78a8e16b429f85e08fd357bc291853f0c091bce31686f30b4d152e08b854a8fcf16142ac83410bf11f8e2a384cf2bde16b23f0c1150f7d1f762a7834d09e919fe05084d301f10c3e33f958b260e472c18788668fb7037c33e8b2a8fb311742228f5c88bf408c87c96371e4d11763e4844708b6110c7a8444788be117422347d3884603ec30f47c98fd242ec230844b22c51f168488f0927de41c23e0d0871e12062c7fa47b99fea421c0c6904e8f6319943ba47ad8ace5022281c503224a336c88b47ab891e4bec52e47a98f520d4c1a58c388f5320a45a54187832a3fba0c1c7f9030e060c0c88fee830f3c0c0c38eee8927199424947a7a4c250fc00e80110352068c1b4814c8d0319f43408bfa8d4346b48d586a123291e8e33e868117d51dde3bb8b4a8f230e3c3d1477796a60f3458f477598ce2f8c631825318711c9e2bf9302811f059c047448784ba031c05b84870e4d158604a809b01da03ac2b0826e8ee716642d1835f0dca549c312895709a64b020f7c42f29f618f40f7464b8572192c21b8ca100b51dae1ca82c10ed30af42884765817e1d6a3b1c55b074e18ec2c788770a391d6631682b30c750f961d683e48eab1d5431882b90a211d5615982bf08451d4eab585e08e9b19f42654745a2f21a8c8ba473f856e0acc27145fda05617f2362cac52a3e2de2254c7410d8a32f41b4814f0e7e1d1433984a9213d1d163a08df10f26474c8f082b90d721c4444d871707d607dc10a8b788e7f1bd41608b0a8d8b1bd40bc83c10e820e7c39f8b9b1482055c2cf86c5029e1f8c80b473f8dea05e43a0963900851b16acc81790ce6010c1a48b9b172e055c36247338e660ae41ae82c1160e58cc42a8e0b16211cce39982c116291cce16093511615134694d851c8487039c121414f89a2053c5588747156a19cc7114729a63a1e2496947238e86126238ec6bb13451c6e35d872e8df3174c9b844ad8df212b40ca81931dc91be6778900703223ed20f1c66703c5075e24c848503ae1372379c61f0a7e016a378c53f092d0116023804521a90866278821909c51bbe9d286910d76447a374c0df00b51b7e1ed825b019e0edc1558e468d9703041b6439589b60afc271403387660e543e08033019a1b1a362c6651fe50be617c86c50d3e1a9c8d344e58cca114a0dac0ed09ca026c04a95910eb20de40da82868d93081447946c786f24d520acc19d02b11546263855107411af604a8222883b11cc025841c8017002cafd44c18016130235dc00b2bcd1ade00587548d5f002c3d6420b8016082a0f0c00b03c1010e00580428d5b002c90e46ab80163142342c00b2941198e005962c8cc3002c731465d80164b1a325c00b1c6118ee0058a4a8c63002c5c0462d8016295a315c00b1429189e0058c8e8c3f002c5ef460580162b72301c00b181d17e60058c4c8bd7002c62245e1801630f22ecc00b18a917460058c7a8b63002c64345af80162a3a2d6c00b18d5169e0058bfe8b23002c649458f80162f0a2c5c00b18fd16260058c6e8b0f002c53d4585801631922b6c00b18b9157600589848ab7002c5c84559801630aa2a7c00b14c9152e0058c2e8a93002c6184547801630622a1c00b186915060058a708a53002c54a4523801628aa290c00b150114760058b9c8a2f002c5dd451180162ea227cc00b123913d60058a3c89e3002c5b644ef80162ce2275c00b1651138e0058b1689bb002c5a244db80162d42268c00b1575133e0058ae88997002c58244c780162bca25ac00b11c5129e0058afa893b002c56a449b80162bfa24cc00b16e1125e0058b68892b002c553448580162d8a238c00b16b5114e0058bf8886f002c56544258016300a211c00b17d110360058c7287c3002c64643dd8016301a1d3c00b178d0e860058c8286e3002c4ef436f801631d21adc00b18450d660058bf086af002c5d9431187820d240aa89fd25360dc4a2042d59e1e10dc84642ab84b63b548fe42398de6494a0cbc1171f86045c2c8854709b2065c11c887a815b1c6c38e80ac842b1d0410a827787b6521a05dc0bb0782002c19f839f07c61f348e982aa8177002c0f080bb04ee21843e8967484ef002c15540bb80160afc58b83e104ee028433a8aa701760aae7058b6284ef002c1ef8a3d258e0d3c09e8b38842b1444acd41d586ee4fe20e4c7450b7d04a600587aa8183002c0ad812901822b546188c0f29420502060c12902b60304005839f160213bc56e411d82c6473c3dc81c88183002c0ad81292942030413383c10151030600583c101820d0415f8b9c81830afc054c597073e578487187dd0f521f2c3e686610cca))))) (q (q (q (ReplayFast.packedGroup 6 0x346290823701a211c211bc521046e08e61a98470846f1fbc1ac839f07860f8c3e591cf23861292117c7110cf61c52115cc571d12316a068c353073e167c2c58181073e1e84068806c844f26fc036817928e9037e1138c5f0742037c63b422787421d1c10ac3a1007e0c7206fc0df0417056c103d51f01e1037e0788e0b05d6037c42a89e7190107c6218801b003a0aba0ecc183008506fe1a58c08837715c42dd416582ca0d4c1a8854682cb136c1a784ee8017002c291854f024216ba005c00b0a9612720adc1f115c2131c57683ed07162b12079c3c102c903c615f82c1161d037e03680d10002547c0ad806b01af0ae41608b2081a300041e080d101ae037c15c9675057e179c362833f01e22e2437a8733176903c6a8f81dd15a1037e3e591cf2d422bc4a8f8bb105762d6206bca252a3e0afc52240d1808603443c996a105822d62068c3c119420afc000839f0f0e327c05c80d10b3e2ec461096ab053e0ae45f740d18b2e0e7c3c381bb030a0d4c19f91d32c020f0465082bf0d324c1c068877f166103465da84a9171101b6068806d186d034662085eb0e8e00fc1c58bd881570dfc060406d85822cfa01dd33501a202ac07c806d02d201f407b80af005a1e7c028830b065202fc0ed803b098e0d5c39a836e807716843d6803a81570ca403e92d301a202ac0369335065201f410494650c8a190c0e48151067e05d408485370b420e8429085eb0cc64a6c3ca87bb06360b141ad8367062215b2068c06d266a0ca403e819d281649fc068803b0aca4c4c9229413182217742e9841f0a1a1c2433685f481a30ca403e819d021205d2055c06d0b4a0ca411c86c280db4bc499a83290412054419f806d015611f406b80d10b1617ac11d83a081a3035c99a80ab08fa01b4194807d02a20cfc0bc85bf1a8e0dac381940b0062037c10380d10cfa311a06fc06f1901034636b8c2501a2317a06bd335015611f4036832900fa054419f940b249255d4acd81f30ada0e7c0ec40ab865206740bc406da66a0ca421c82370391015e036862d07820b4c02b85a706c60f7c0b580c108ba10da02bc3c107be0e941698d6310c21f4402b83e2810f171c060406d87820e941a78935084a350caef85a70f96473c8e181d302a2341438d83dc806f01b405084d500da00dc901838106ca54241ea80a1075e560435d86910156025410f838301ae021c14380f50cbe035406f86ef21f6082c11882f109b9037e26484c10b2e1542043c0c7024e0bfc181827f0e0e0be2036c03706ca021c25f806c810f00dc1b2920307aa02acac080df010e1f1c32386bb01e20eec397886b107a1aa415b84e4810f48cca6a808701e503c61ee82b701bd00de01b82e906d648141ea83af25a202aca3780df0bde1f1a06fc4eb0932037c078881c810f021c26a40f381f203dc0639608810f08bc11381a880db0cc407c4037aa120dac90283d507060ebc140828304ca4b4435d869101720ba405580d703020854110806d063e1f1c21c80f30e0e08ac07b8087037e514437482d91e463c6c01b86ac85d30dac9028383075e4b4405580d7012a026c050821f05d202e407682c705060c7e044885904290b1e375957f040a39e417c4215892a22a424241fb8b2e024c18741a789a61882019c3db034e1c64757829b247a1a1c34182c707da00cc0fd8aa105822b8a0fdc3db034e1c64757829b247a1a1c34183b3058e0fb401985a3055602e4a30859309761994262802f1a36135c2c0859915ca13641bf8ae680670b1c0d3871907b63abc14d825b0766121c01993ad247a0aac05c8215090207ec2cb8c9f0f161fc418f84a2842b0b1c1f6825b0e320f6c1d981a71d5e0a6c24380330d3648f434482ab0172085461c8c9f0f0a473c6f8837f18c508561f6825b054a0ecc233833f0f521ca402141fb8cbe0a0c0fd8214858f069c38c83db1d5e0a6c12d83b3090e00cc34d923d055602e434386830c46093c72f8493090a161416385f88c47069c38c83db1d5e0a6c1d9923d055602e43438683094e164c33289e30fe22174705824f099d00ce0f3803287330b04267425184a2151c1ce849c84a30e641d184ce837306e430141cf878e1f0c12881ce89672014918423984721b9436c414387b6050c41a445dad4e1f3c376887309661aca223c6e700850fb63a3803e84c7188c1314159812a05620e4c7c908ba111c3ec8f4e807f542439583d307da0dec35084f7007e0724021872d2626060a396c41b083218543eb41c980961cb201fc72b07a60fb41bd86a1008600fc3c681f502f2060c0e4931e807f0854a8983d314620804339804309ee1cac1f6837b24621a842df882100c2060c0bc94230b42536c2b3803b054e535c90694850be63594663803f192a1dc47f048218b323e5ca6c472b87a60fb41bd8a3124621a840a4957102f216fc021806105a90a2633482888393072407581828dcf05240be46a1a97a0c62310c67f01420cc612180f6863309b40e686e70d421b4c18c849509c6188424c4319a37a1cac1b086a105ee0c6437386d30662208218cc4bd0632407a198d1bd0d421cac1b082f710760cc418c901f297e4be2373c6e70d41208e333855a8e570f4c19f93a5113a1a8436991bd0dce208c395882789320af41d3472b8e56219ca94814f057a1252411c49d0ab618842a148218a46) (ReplayFast.packedGroup 6 0x1e7202cc017064e07d4342805307820cf4133805904c30b04277405981520b0424a40538a8e17842d68d49099d005e18f8e5b0d0e0c9c0fa8053002e016433a876a82371da426d405980b21a0c06f80fb057e147206fc2bf0c75018e3fc80de80b31fdc2c340179cb61a1c2d286e500124c8c31291d9002d014e18f832703ea032402985870a8e136c0b280630b5a396c343801704c2038437281730b4a4c8c0b8805880c71b046b1811b05c6216c16187b7078a018c2884053863e07d4029833d85820e520b9c17301c6085c19e405983b603bc07a829726c614dc05b85670faa01640e34351869e57ca02bc05700b50d1e01981288683134431d433187321252193c31103ea0c9c0e895ac84d71f94135814686531f4c316432786220c7e0fa8128863b4aac3b8431985820afc15c8b0686230d7c3a086e529b60bfc1f591f10afd0c2e3328b4a82eb04040ba86ed25d90bfe2d087fe85e319f424c42eda4d24b7492f84ff0d9e106c39c91de85d317049814121969a2a740908b2e85cf01c440f42d985360aa20bec1ab02fa010a0c2c8bd030a12b2082c10502120b4a0ecd48b03b10b4e0d181d8859724fc24480b501dd0abe00a801d01450ab605f829b01e90a7e895869f2239089e1138206851702fc3b0427f82ae2642135c023003a039211dc2c105722c8c2058b2a84730c2c23f806a846f00a416086b4845f1334035422b8d4e1a7488f4185830a06340c48ee8844f1a9c3a74215841641ec353908e84171a8c3529078840f104483c41fd809201d49da81fd0766028c7998487005907f621985d32ab907463a48129039300cc3b54195a0aa065484641b980d618048334195832606547e88d531e1d0586165816082271a84089416187e6056caed880282b7056caed881882b70fcc0fa83d52462056c35086e30d5605e40b092d3003a00440a295db2d5a07240dc81ed1022053a0e4cfb1022a07220b0c3f303ea056c35086ab07aa48c4aed835102c2072615e814e82c3165c21688110f661e141b991cf295607441f481b882b70f549188113056e187c4088436822749f42db87f3141900a60c0802881ff045408b8b8c81e7136c24c8697092a329407f84ee81e305943ee858681bf15041a0854e81bb16ac75340d988fa072403540ab8be601aa036c40500d701ac06f856d01b2317c06e8c5b0ee6037c03580dd18b615b406c8c5f0b461d04372838700da17fc2b3956480db01ac06f856d01b2317c37a806d18b202ac0ad848314e5037603580df01b2317c2b686f500da037c0358df10f26474c06e80ab02b60eac1e387210d7219940b1933d021a1fb43cd85150b2e1314a9b822b0806143c62c40dd80d6037c62b40d98156056c2cb83ab01be01ac4d9954b239a19f443380dd01b24c1c4d1866705cd037e079874701e2044c055815b01be2e244b880f307da25ac5e681fb0429037e06f80ab02b6165460e40f181e2037c055842d02b503c60788042822753ac07940df8f0a473c079874703fa03cc3c291cf0226145406f411382261e148e7820702c24a6c036416181e61d1c1b086ed0e2a1c4430481612766009a0b0c6ed03ea03cc3a381130f0a473c612948902a20c9c0b0420781e61d1c0788c21075a0d9ca7e8b591886089a089c785239e03cc0898747040e037c01f929917dd037e6f88ce301bd081e079874703f9037e03686f501bd044e0798747022601b407880432cca1e12089c0f305a60d8437687150e221824ab8811283fb03cc078803f2532294a0b0c5a106c21bb429d95bd0afe15ec11740f381e602ac0ad874307420bac1b740f381e601b41e380f10a4205541b880ab02b607f41d081fb06b21ecc1e9816083fb03cc03683c701e21484055815b0b2e0f54156858b2d6e0586518835a81e702ac0ad859701e214841b8831906b20f2c0fd83a101e64a742c596b7137e0d6a079c0ab02b60dc418c835903f603ca078c0f12a1103ce3a183a081e31d0c3a380ab02b603cc8f788550cce205c1d580f100da0e84135828a81e700dc1ab40f18e8e00dc1ab80ab02b61d0c1d091ef10aa470cac5831906b102ae055836f01e602ac035856d01e20bb41ab82bd08e103c6055836f06b603c4079c38b06b103c6035856d076253fc03683a504360f4c3a195f903fa0e82055c0ab0e8e02ac0358c5700d6547c5d0956310aa470caa5874118bd035e26f934e8157547c339909f0cca199c5d6406b80d6035a043c2bf01e501ae15f808701562ed4035951f02b60f0404380df01e22774612846f19421f345418557046d03c6035951f02b6021c1d9813d08ce01b41a38b5c815701ac10381610f9a03c4035803301561bd403688cd0aae297a055c03300d60f7c055416182b6082c1e081608417474c07880331c1630720b0d529015103461e081611be9021e15f8087073a0f0c33e949110ce12c48e68813260d021e105806b87be000406882b904720d64036823b057e0d5c035808684770ae41ac823b01a108e606882b906b208e40ad823b8cea0afc1ab423984720d1c238423987820afc1ab80a908ce0ecc1ad42378b8e01b2068c521073e03442c582390b3d034611d85d109be03441d082370dee16943ab8d0502e61fd211dc23701a20e843ab85210002350c1ad8737133a05c40b9863f057e0d5c05f96ab28d908de29080fb00d9)) (q (ReplayFast.packedGroup 6 0x41741ac906c821b0e641b8905681bf037c0868129027a046a086c0df0252001c2cb87e30b0a0c1c262866509020bd442a87bf08061de408684d70a1e142c09c85650bd1037e0f080c9002e030409e833c81930324021801701be094400381650231032602180df000e03242a34119abc21f343c3859f085a152206fc129002e00cc1ae80df0e6e07440ca41118572015a01cc5870846151c4e68588800f0cc40f4843708861814003849d2b02148c0aa83d314621d0c265874d260d001e0ad80c5029e001c29183f3099619f43338e5f1345001e2218605058a07a421b83c707a6056c062814f096a0d140aa832f2536073c3c987950f6a0dd43dd825704aa0c6c3178495068a0b140f68039041a0b7c00381190222127a0f4c44102b700dc29183af0886109c0ad824f06ce10dc0f495930995056e22180370a4612740ad8437092a1814213929b2a5e080a0adc0370a461114265874302b61252222c4430c0a0f1c01b8523084e0f4c24e8345058a4a6c3ca87bb063608248e4444388861a8421b4443839a1106159814e887f0eb41ad917280c7018c20e8586887b109c0aa843d0bb20bac2fc443d8302005c355443ba532187a21cc0cf0a99109e0aa86048017002c29185af2bde153a005c00b084e10e43018483093910e600587e9084f126c3df86650b610b462f282d11dc11096834905906be41e2210c5970125037e21080df0b0d10863a1816109e9107603185e1068a151a1e4c3c90a4a147c28d9010837f074c0df8b3d068a2cba0dfd2fb037d10467b483ad1e95102e1d68efc881310242058fa506de3e82205c29f06e63e72204cfa31f3e0dc47d344059dfe0d6c77e43e9a41e26c414243df8cfa2d4a1e5c74104ed084e82e821321050bb60d382ec86234ed44bb80f6833b16842cc85bb09be5ae428586150e121bec0be8d070339087e77d904903163f9a0cfce1f0f12087a0cec41b23ba1ce40be4159a2ca0d6c8a14141ab16126209bc5110a3a163c0a0814e818b0eac1d4814e80a70dac029819f033a031438583110e1a1f5a062c0a1033a067c02980c50f5a0ac2062c0a1033a012c0758cc5026e0314029819f012a03b4033841b24d20a1413a82690ba618542bb84e104de056405b82232cd64aac0608b0c833b0f2c09b80c5033a067c424870b0a1e0da43828d35018231a45738921182d0f2e09b80a1276a0e6a1e1d2ab160d0e6e189906d21060d6c82e438987120e641d690768713416c14f90588427016483c41c7a11a419c1d69096826f0d8c0ce80530426203403a83690142071c960843327de03b42e98265013603ac09b820505520a449558275160d0c4e1898373075a415a189d06b06be416a163cf8d1f120d6c7c342138b42084a158c04b083209a62cc9604845f433c864835b218504860908b2f167a09a45a642138a72159c3b794da83eb0ecc14341c78b421eb41098726837715a40dd4159853608b2062c053033e166c8db8379250a03b406287ad02b1014e1b1836b00a506d6697850e80a706d404a819d03ea154c029836901820c5400b809b038e14d405f822f0ede14f438282b10c260ddc3c6812885630814189422f83ea02540ce855300a60da4060809b0142533cade8561055a04a20dac095033a07d42a9805306d2030418a809b0142071c0cf81b5045e4fbc1fb85d3040a4aaa117c19f03ea154c029836901820674ac88389070206d404a8315002e026c0e3876f0a7a1c1418982050f1a0b1a029c12906d207d42a9833f00a6096c04a809b014206740cf839b045e0ab4a92837907021d9ca06850f01ce0fc4363422f84b606740cf8561081201820fac1c70ed20b040e3c36b09b60da435b84ef033a0cfc0e384950182005c24c94e1092e137caf0877b0f9a1b4c2bf81f4838f0dac26d819f0aa6138c1178567236e071c1bb837b01ce4c7c15884ea845f154c27184850cd6164c050836909de003c24b806d092221743f8822f2a6d01ae22b806a8777192403543b588b201aa1d6c45500d50e86264806a8733114403543918a8a01aa1c3c44d00d50dfe225806a86e711240354371888a01aa1b7c44300d50d96220806a86bf10fc035435b887a01aa1acc43b00d50d5e230806a853f116c035422b84560a7a1a7c3b30b91044e3a1811282bb0e443c8402980520572193c5930ca90c7ea3385fc83df005c0f7412b876a04aa060c3df018102662ce80988197033c06543118c161072171c0cd0cad0b0e30b878e83eb165c21341df86a60d3c1a48b2c83a7123c3d58a3482e7166c9428047105904ce2168f212a95021e00e87a4802f0c4400b4059889e01aa00bc32703ea005c0438547099e01642c380c9822a1efc332858480b3032402c408787820c9c18f801700b20984372817303ea094472d85a5010e0f8c16085e7067e13d41ca816f0b51021e1e087cb0f9a077c8e98d630f96473c1e0808703a6209424d405983ea0c9c00b8251063e0f6c02c80a90782018c1f187cb239e048c301929b0a9d048e1e083e30f96077c091854119421812091c2c50f96073c04385228153151c2f085871022133a02cc18103ea0c9c00b8251063e396c33c85a50dca397c02c84e92432108417183c101521564099849c81530f0472f82c30bf2129c3f3812301510b8e2a38585098a1204afc924d09710b0e7058855098a) (q (ReplayFast.packedGroup 6 0x13d40c987be82230cfc1f740cb8ed6009ca5386610ce6032c19f811f0e7e029c27540cb8ed619cc3308027294e1cfc088870d0436441c06590dc8223047c85e90ed019708a427540bb82220b92046c0df000e0e5424c96070069017e37c936f09e620d2020c3ab068a0b140e7842c806b13e427581fb0931009e01380350082017c275808d0e1a0d9c259873e811b017c0208035004e001c046803706c20d9c0e584f4811b1cfc275405f82520106013803503a21c3484f833f0cbe181c020849905e2561c43391d32c02001c09f866d01964dbc32d95968083181c020884d03f1010637c84f3028500d601a865f004e191c02f880f01f212fc0468041274a481427583d5028213f424c408d89b602ec044405f806a181c013805f072a136c1e0865f011a001c75c88170f2602e466480ee811b19b412f83fc80bf009c1f78041075e00dc90281cd087213d41c08707000e0c040e5404187de009c0204035804e074401a83ef011a01062718723056613ac08f86a1000e55bc26e4035804e01040e8909f0e0e426c8148f07209a40ec11a805f0069074633284848387094426d8685025213bc0608122808301043068e6902f9010601384850cca023426d80bb008102369fd80b9019e205c00340818e1a3c8c040824904660d948724081841e0d6c34740418c1a194431b92690425009e04080410d260b0415b82bd004e02343a481290ed6074400b867504a5023604080410d260b0415b82bd004e1d74383811f113a0afc31883d11a8a33cc02194630c3e169c1a5808d1e45009e3838701000e070c15f80272d1e187c318877f006e1e4c94d862c857f4ff4a5c8211274a00dc0e6850f0de5070e306874902521dac0e8801701be07e4ab387e3057e070c9bc42bf808605e432e821e84a759640d041cb89ba204427741a18b0e10142c4416f8b8e05bc447412d8b3a48f409681ca81a318dc1fb40638a520ae41ee862b073e0f04004849906a60f8c3e587cd239e37d406a806304ce0b3c068800680c7126415d83a6801304a400486af00120afc194825300c6198c1cf954b10ce21b443784b10f321f44b3a80d10aae0cfc00381a10cea156a194c3290011094e004825306530b0426e425380120964129800884b30b042784253a6a21aba004c009000e1034175858481f74ff410882388013018c07d8253001216b2129c0fb00c6103412c85471ac6112442a40fb80c610342f0858904a6108c33a851109861612031c063081a19f4031858707464c1c20640cb8e921dac1db80cf027e0aac8984063873e0ae415f80fb06521114433886d10de474c3cc87d10682018c065865f084d018e003886307fe0ecc03140fb881a176407d85288893470c22243a382aa17821a8d54b08190c8e02583508503039c140429581aa0e8c16295390dae35fc191886704120a548e982a523de18c2222d4910ea5110e7778ce9043d061e042821f0312061a220d023053e0164861443f86ae01ac8ab441188223d8a1dfd20b05f100369dd800d0a1d0d4602880f8839f073c3c24225877e0d420e2c0eb0d9904fe06783b7027e08943d781c4886f096c2af82a486370544a11831b01aa58ea213c7250b06352a202c5ad0fbe151a0f8c067276a3fac7f7835b1fd1077e0f885df085d06fe0ef81be851f2c341598b1e82b32c440368b128227044c0ac805906de44e2089d18322960d648b640a7846208f4858403d807a03b423a8633250e0a141478297014e03ac08940a78db6029c3b5428f807a11d40a9c6330ca2535c9a981f704ed044e13a84250809029e23a86a102261b5201ec03d00e2029c05084d30086054c31f931d044649fc3508235a13e41340e8816482a7423c0758f8f20be40ec6e99084814f0a5c101403d852e00f4101863f00e603ac05084d3263a088c350909f0ed61d2416780c8807b03b4075905f04060284021906f1f1e423c81d8f771fe608d4147803d014e054c69441fd8866174c0fe94a48407109c21f820306e644e2213d14b23320d7c8b64425a0be0d6c837440b86ee53c2202d14b21a245b47d490f721f900d601a8df9287510062008f0320b60d948354401880a01ac1bf9056879f168429683272b6a1faa193c5b508d509de20082771cf10ad62cd8d4b197a0ad491280b9064e53ac1e74327978a2ee4aa78326879f102c21282bd079d10961f682b488170ad465e82b307da30121e7cb61166e202c59342b5997a0ad46388c630b36352c5d386690cfa13b463842b58b36352c15a82bf17710ad615a8cbd0b36352c2c6434986a60d245a14195832a2b8a1dcc5930b2e2b8a1c4cfc1100241aa1bac0ab26da0bd219ecdb91b5a01ac0e34331a29a44ec1bf8f48833b16840ce957109be066c3b642f585ea0cc41b983871ebd0cc67a9835722d90cbeb59828885eb3d948cc837f22e50b7e386823885133c3c833836520e9095e3328667172d095612a8f5f1e8e0eb47b2425584aa452c1ab915284ab0ed403591988427084c7a98f5f06b63d1a109c21322960dfc89c421380d60d948b6420da4c61c0429b41b383660ee435f40dda7e2529c06e94a4840710fc8a941ed80ce030c15841e98baa12220f0c289029d071e782840b1e05056e0ad9066832b318408b83ce82b742340358f0e8273519c03380f88237071c2da81198712084a086c425021a) (ReplayFast.packedGroup 6 0xac1d98013051600140d8825d048a00cc063828704ca088c309884d006e035400583d503ae1f1c0758226806f121c0154033849e017a015c033000e198401580190ed61a84b008855239e00dc15e929b09b900de2688018806700ac3b586a10032060401983d3113a086c3a1836704320af43b140338ed619cc01583d3113a0ec410d86a100160f944198037009201bc02280330ff600640c086dd101a0c5434a92e7276d01be024866100320604005806f012214ac6ab83148093006402484dc80df1984403801880931bc4277403780561dac10d83d307ca20cc44e87090ce6198400588150b3a46bc26f91d501c602e42848403006603dc25f84d508c61dbc6ab809109c61284242403380ea01c43b7402b8eaa00ac019866700920f740378037000d01be1d48667003247bc2cb88170f7e215405e810f022e03f2024c01907aa1d0c9188a31000e1f8402d4037805600cc01b840707b900de326845280670acc015c6310716145a00cc043006600640158675025100ce3b5802b8032010c1d8836b25a20fcc01b86730cc21a4435d90988033002c00c804306c600ac03780df0b8a1dac003800b006603041a8886723a64fa2019c033025100ae00386a107e600dc01583dd05660e9a015c59727ca0e5c01b83f30d4200ac31886670e3900ae049964f0a2d009e00385970756002c03790972c061a744d140198032010c003802700fa00ac1f9803707a65604968837b0196012426e82bd0a3901264138d7f10ce21b48e9879923de01242ad8295293900ae013805f004e00241ed800701821a14015407d804e001c19f836b06d2002406083db0057151c2f084db0b120b1401582bd026d00ae1e3825b023a21541838584804f009c1b58128804f009c01b8128804f04a4013800b07e6067c42c80dd0f8d009e003839507e600aa00cc0070016005c004804306d600dc00c8027259e00ac42c87c7014259bc1dd9103046244a2015c4e309d6108424c4027800e006400b8009006e0dac0059581097a050441d82410df21ca200cc01700120dac01b800b0cce1474331801907a65604968882306f60b1427184bd06862164104880d0e52190c18d853c8033005c00480370c6200dc39f400b8032002c31c802700fa0f4435083612d8a088c74a889d0056021c04696350a4e1d62046c6391d2a5b140528042805726fc380802a80fb009c00594d507a6228c1f2800b0c724b4c046807d0db60064043834d1006029421e8ff8814b1c340c2408d801638e4a6a8027075e093c96f8cd12ae5009e00c807901e2009c82a801900f203c417b8129004e002c3a4801725e21dac046850302f605e41e2806e811b09642c440798252017e3b58033827a00cc0044027804e017c1ae81c90011017e01394330015009e3b5812900320db400582170e1a009c00c800b0c7219443058765055e056a013c01900860db4005821703ce096c195863924fe1c3432780ad064a0edc06482d51ff200c484680f3058211b428f93690b1100660138363001605bc04680d500f2029435080e100be02844cc81a9024e006409881510182037c40e840c80bf017c052c00b2d5e0236005802706c6023431c86bd0c723a540d4408d804e0d8c046888f00bf002c0138363042e0f5c35086390ca207dc418805e811b009c04686a1014203bc3cb876a811b002c0138167042e1a8431c865100bf1d943b54027801618e4013836b0e51012628e81630b1d009e3b5800900161b6c31c8027067e1c3493f94d5101a4b4c05286df00660044ab3801705ee070c06085e10b12058c698823f1de9009e004800b0db618e4013825b0cea0f6c0198e3925a6508c0089567002e1a140e180c10bc216240b189db1de1009e00586db0c721e24923400b804e002c375808d07f20234013800b0dd60f941e9805f006e01241b380a906761b5408840a9804e002c375808d06ce0f941c0805f07660fbc38383030e020f4c8de803727de11d404b92450a7a010c35586910f721a7c7f6408d80be009c00586eb011a04f4094408d80be0d1c004400b80be047c00580a901be1d24199808c8153017c0e6800b80be02a41d7812300161c34a7286bb24e1002e091805f015200dc08f802707de4e9490287070816002c3af81108247017c10e80a980be047c013800901520284094825b07b60a9407383e881530024003865d075604a41ed80330152048c130411f876e10e2088c0430d761ee2065c4f1057a163a037c0df0e91002e0389245060a06d4005405f81961dac39f805f2a1201bc34c81d1057a18c431d81610d4210f440d406f8ed6017ca84811105ee032c03785b7002e07cc355817926de406a037c73f000e050415e83a70c6218ec350843d00dd017e39f81110196001c3b58027294e1c343a1805f023e42f40a0860726de19bc15e865b2b2e18c208fc73f0d4a074481182bd01d62384318405f8e7e009c02f82730d4a0744318822921ce03ac470405f8e7e050415e82290c6243b41e9860700bd044606580070ed604443a1811f047a138c24c83ab0b2e09cc17889a2823f001c01394a7023e028409f9619014e050624c82f110ad04fe01394a70d32074411894d72165047e01394a7023e0bec0e8411f8e7e001c01394a7023e181c37c936f0cde194432d84752b2e408c1ee869f10ad047e00380a721a2)))) (q (q (ReplayFast.packedGroup 6 0x15bc0d3800901ea039413780ab086202942b98053001e049c0318eaf282e0a8c044822680c7023406e8673060a044c383820a801f018405580c101c6028403083a1001202540558431014a014c04d80630396003c0e482c305f9018e00280890db6559c08989d30379003e0e58713039216ac10282fc8013018403a8053011e002430481f70e210026050806100ea026c04793bb000a022402983ef01da03ac2b8856f0ca2177c2ee86390c6a1c440318009022e003c368406381da03ac02993a1067202dc0b3826e8013029415481c50f4602ac2b780630eea32cc0d0866500121b2489680a703a5018e0e287a300c61dd4036866522b1071616082b916562c8c1758a98811f014c030807507de03b404d80eb012a02ac05285750ae615c42b781ed04ca493c0f781c52d8a07cca52957f12b209e42b0874b011e59a20f9c85903a6037c35883b301821dda0e2c265038a0f5c3de923d0ce107be02993de83db014c030807507de03b404d80a101d602540558431014a15c42b2856f03ae019c20d817b034e56ac90580c1045a170c3d1909106e61d120ebc2030d4645dc8ce835b22ad074e18c828e83a3445c88d8359221d073e09c81cd8396023406483a101121bf48c141cb839644fc89a83712291072e0e5916106be46020e5c359073245aa0e4cb4d07222d3a0a9c23d049608ba002c1530009070e8658004837f0f3c00241bb864e00120dac2770009069e0f68004834b0ad4002419d833a00120d0c2690009067e1588004830b4f540024181879600120bdc2ed000905ce0b9800482df122c0024165837600120b1c2ff000905861f6800482b7069c002403f807e00120aac7270009050e0f7800482833564002413f8b7a001209ec2dd000904de174800482671eb4002412d8cfe0012095c3eb000904a621a800482474c6c002411f9216001208ec4f70009046e37a8004813f027c0024117ab32001208ad30300090446a5a8004821f52dc00240fda9b60012079d571000903c6a6c800481c7555c00240dfaa3e0012067d3210009032e942800481934d4c00240bda60a001205dc5c1000902e697080048157168400240a98b320012052c5a300090266269800481271d04002408d8b7e0012043c5bb000901f62dc800480f316d400240758b660012038c59b0009018e5a682bd056e2e945f281d52479016602c910a80c3014c050809b00c601c48228061209101c60028063014201c483580750cee41dc09c835920b501d60758075198a34bc16b4075800a3e34835839b02a612dc8434071800a018c050808500e201d403c839b0626054c3e280890d32109203cccc51a5e41bc351906c80eb0014076809b014203ac029837306b601d40338cc51a5e49a420d8599204e09d4142861505da08f46e4909280eb00141cd82c702a612dc8304071800a19dc09c806f80de41a41ad905880df0dbc02c905680bb00142df935301121d04089805d0d021a9483e4063a7de0014050809500c619dc2dc81390235018e07580ed052e1acc21980db04ca07f41488275050a0f0a030c37306b6410c9dd904a80bf069402981a280b719641654057873a47ea024c32101ed01169bd92f1055100ce15487010db61c341eb87bd006501063a380048073330c0024037aaca001201ac0050ae615ac2dd857d072615e42698326806719bc303860f0e25009e013821e805754ac0024027837e074a00cc07527ad002e23d80aa80130844a358716800f061c22140058056001400483af004e0f4c3508007035a033c01990d4800f001c00480270d420f4c005800500560064aa9854300821762013c00b000a006401383dd00b600d40998006806b009c0048005005600640c0826d2cb21bca013c009001600ac00c8027000e09b4b2c8035074a00dcb2785d90a7e164201bc0190bf214fc2d84035801600142ac83cd0a85009e00580050056099c013855d061e150a013c0190016045421687bf0f0a19948e180448013002c0048005005600d42068547004e04a48f1809910aa0a4a01ac00b0012001405d800b073e00640c080630012001401591e302ca1e02019c2d10d05002e015800b2c3e005c00c8033074a00d401b85892ca61e4c8e98ded0b0900de01983a5044a006201ac0330056002cb0f80df019e0edc00b83d9000a006401b89351a86015c01a8626806f00ac005961f01be033c1db801707b2001400c81810846068401ac2ab025900ce00b802b0016587c00280190a8e15241cf81650b3d008631e801b80364962005c02b043a00640c0801702f21aac002802b00161074010825b07b60db4804869d0d4e402c802868900c21b7c12681c28043006400b802105721f4a010c021000a00ac00c818104a5008600280190302001c32585970071001603c83670009006e03a8020800b00cc8de802b07ca00dc0ea826504420e0476c884d006a001400c8181003604ac6a585670aca012435581550a72187c03d82908093002c7f8869d1fe9006e01a83f9237a006a022d58b07c100d61b38037237a00640c0803501de176c0be4035800a01c40958035000d00de01580cf000e02e401983670efe205c3c9929909c900d6019802b00321dfc3c9929b0875006e01986910d7600cc1b380070032002c21e80352032092c8054005806604a401583b306ce0f9c1b3801b0046) (q (ReplayFast.packedGroup 6 0x51c3d380d319464e8c1528081038a1dda035c1bb010d0146a28809900d6014407683750d4603b404c945100d63c14841837f20d901ae9ad85d5121e174c8f6926928ce496423480ab01e6137c0dd81ad06fa0e3c14196a4803f026400f40479ed20d948ab402398da2bac638819718cd003606f86728013071c0048357076a416a004d08300d64172000c65f0002029c03c806d0012008c023800d0e1a007c4568374801b5304053865f005e01d4011805b03760024006804709ce000403c806d02fa1404044800a808f029c32f802f0046000403c806d011640ac2004023814e000403c806d198a02241cd400d80ea008c08495b70375002600080a700f201b40588009198a010c006839b0e1a4be2006c0a70162002466280ed000201e4036867301be09941cd804700f21c343839287069e00340a440b18002029c03c806d00ea197c01794c100b606ec08280b109ce0b4c05a85010c0e002a05ac2d300aa1002058c001014e01e4036865f005e022c29e902b0e02002a036c65f005e19cc06f8265086610bc92c805b0116004403f853103b206a40d1836900d9029e13283f7014e022408640a786464db2050c7010071027e1b28f608137026c8b7406f80de073204dc33100d63d5204ac7450d3a1a648b9408f875a1a748ac408b815602a406b4083909a089a030c0ab00c1018e386808c80bf04b405780f6809f004420c80ab00c205b402f801f0d66595406f804f0ce60c7412a404f802207fa01ac01f0156018403186b30b8e4b0401a925901be049413d864104ca076c09480ef021e032c088825501aa06f4098837704ae0b64a2683bd047500d6027801f015601842e392590bba099401a81690a5e020c21480a901e6022c04780ef0efa243c0d881ba811f1c7c19680b50375022e06d80e10e3e0e340dd404f803e02ac030804e810705a400f807f001e020c027c6b324b2174c13282050402013c07781d5086e1f92041c6b324b2174c132841704aa10a418e4035806a007c406800f00be022c3a8825524b21904036804d050a0c7201ac16d00be022cb2a401d8116003c00f805f0352020c1b4842f0bba177c2188011003a00941fa814d038206b403880df006a077c05880a501c6057a045c00f003e017c0d4808b04aa04d409d819d07ea030407181430f61022e3a8819d08d1020e00f800f01ee03e411c807b015e030c09c406d848e053405581050a75018e05e813904710176404817f083204140d0405385ea170c351869922ea0dfc7b3401f80a6003c0059269003e05f40d4875100aa4774a6191df0ba60bd402e87710bda4b64394405d801e06a40be8101050a102c1718797240a030439487c70615007e029800f001649a406c805d063e007c03a80e300c60dd417a85f1082a0144426826524fe19b407786b10cb60ddc15387e480c70c7c054861d24d2197c14280e926b60144063861503d2018c02f85010a0a05741be876680c7197c2058285018e066c3cb8555215e03040a0920b0cca48f43ba401f80ba007c007800b063e03cc1ba8015002217c41b1817e803f003c005805d063e03c4052856f24d2036432f8285081603a49ad8051018e185490581a1003e48f40cd808327121c3a02ec0e3001e19cc17a80598ee20b040de4053801e002c06f8117025256ac13d813502d647b40d281ab05ea0cfc4ad8257028212340f1400f812a028402980610ade159405584310012003c06f8117011601743398059025204d40cf40598396110402c8113047a1dc202ec095001e02840048061015610c42b7809b27760174ad181ce80bb028404a8061015610c4004809b277601ba02cc05903a1003e03080a500ba01b400780e30f45003e03680090142014c0078243012a0184055843100c6102402e8679014a023c04f83df095e0bf204fc2ef25a1023e02e867900a6003c12182a9011e026c10293f10ba648f41eb8728811f00240508053001e025403080ab0862018c02e8679011e072c02c809f02a6203c17c409f8142025403080ab0862002403180a5001e01740368053048610241ef95810fb5023e05091ed05f101b60318053012a028403080ab08621594060817b0735018e69780a100a6033c02e800f0486002404a8061015610c4052806300da0f7c0478f83047a016604f836f00b1027e886835b2229023e0308053001e090c02e8063019e19e405285750dfe0aa43d1406d85b627ac8b0406380c202ac0078009011a02540508431014a014c04d87070112018c089405d8012023403080ab00ba028406480950862026c9dd83a1230a459c1ad914480c7030403180c707661b82031c77103c60aec399405d801202540508061015610c4052809b00da482c20d810c801f017400480f5001e038404a80a100c202ac21880a50aca15bc04f806300da02e465780c10f4501b6036808f230a0dcc8b3408f853e0dc48b7406da33645d41b7918c80c70174004808d0e0e34bc08f405d801203d400780e101aa02540508061015610c40528139013e02e402e8063078208ea031c7a30eee0e841dd918c801f01842b780a101360254007801f81860682007c095014201842b781a7001203d4072826f015610c42ba857300a6003c35083d7003e0b340b3883105420a6402f96690182070c0d981cb05f208ac13e81530391003e04a80a100c2) (ReplayFast.packedGroup 6 0x2f12013d6a10b3e1e4c1a991d32c022aa2012c0010cf204f40558031034a055c98381e3004a4212011c0010cf206f484e8023027a02ac8269085034a0634012c51b1fe614cc8374023818a1e0c1dc89a280434c1c0a8815723f60d24a0e842a803b0054000806302b5004e00a812b0d22007400980df0c66005432780ad0002023407c80f70e1a0334151829b02b63abc223401d802618cc66880150256000404e80070e021c1c38680210d161a44329825f0266000400a846d001e039c04b80bf01be04740958039003a1bac0a4957308163e0c1bc940d02160d540a8823d0582052402180010052008c7eb866503290076146801508da003c04b804303ce037c32780ad023a0074a3681dd1aa634d4018802520a240cc8268fe70bf601a2012c349006900863198285004a1bac010868c8027005400080a9007a009c23980130a11009e00a800119a200f401f84790826047409580070e021c1c386816f02b6009c0978001061a1a42013c04302de02a406f93fd195605142058103066e009a01fc0a9002a04ac000863308ca4dd4284818501f60664383840b04be04fc1318690807b0004099401f800201c408a801e806f165c2c98afc806b31a457384831875009614294172acd008612f81f4803f178c9bd401d860a0074a5382c9017d007618183050766529a004cfc3031e411a001c001001204e4054807d014a000c2fb804b083600541df401b873e47ea00ac0091a5e000a009c707011900465f382c1164d002e26f969280070024000832301f2002c00193bb01b1002e054946680130004037800101a2000408c400780020232002c00100c5000e000807d01560c42000c0370152001c04c800100060094a6780610156137c99187390675000e00080031a5e331404c80050b8602541b99210800b000c04c80010096106c0238036800702641cd804d0132002400280028013000400780eb006e02640398707014620e42874003806e000402680030e1a003c02180eb0552050438087070a1e354c3dc8d351321000e03a84df0e620832000c007013203bc005800300120a24000801c801300dc00380990036009438f85dd0b9a0022001c00b0132000c2e9860b0c22006c0294003801600dc04c80550836004c0088003071a56dc0b296990e0e014a001c0070132106c008800300aa00dc004817d05a600541b1805c802b026402a8037000e106c0088003002a00240bb82d28017001c0778037013200842e78005003e010c005803500aa106c0088003001222b40c140358b9e00dc0548099082a482c73c829b014a06bc01a400b80420264002800a806f026401b8005013200f401f84170002099400d804d813241d4846835b20cd00f601b803d006e191c04c803f082e0074042804d0f8a1a64837404d809a1a64830835b210d01362129084807b001c9f7943501dd00de0268037007a0084908404d813200fc20b839a806f099400d8099007e105c4268001007a00dc8d5403d813200fc20b803d00020994426801b0d3a016201ec099009a1a8c01e8254809b1a8c04c808f0b8500fe026920b009e00fc02885d30132016c8d591a92056006c01bc03722ee03ac25b8fac80b71a74026920b009e00fc02885d3013246b4815801b00b345741af917c80a31a8c34c91aa807f0134003875b009e00fc0f1867d2416428a01fc5d30132181c305804f00a201349058059007e038c00d804302c6084c85182e704fe07c202cc607009e0264003875b0c1a182c86e915b1f0209c40ac82c12cf22e8a027c04d2416174c00380990002006c027805b0c1a1d6c386804100b2084c00782af008605cc13a93e7029e514c07f8fdd1fb60d6c7ef405b80b6170a028c04d2416174c04c81f700a200042e1801b00ca016e10186990d4602541ad915480a302640fb804d2416016c028902b00cd0196815804e80b7174c00d404d809a024c0da8065000e029439e838306ee184c02d809903ee19cc0284067813206e202dc5d50ba60264986843329f6496487081be80a3075c027d28900ce014a026c021009a39e404c818103ee0e6a026c0a5000e026494480670ea2106400980112522000c960804d037606d400f830905a5013604c8419002a175c00b84e6808f05049054021800e0264010403589c201aa00dc0070132006a004c0ab0152137c0354007813203b40288007015601d41978008800f001c03c80a900e201440768099006a0a24930943f0f4e076201ac07900a203b404c8411087e46741da9150800f00d40034037808e45dc89e83b51ead00d6a3080ed00b6014404c8035003b084c34c801c806b059448785dd016602641c6842f00fe56f43808009813203b40288008803b026c198835b013d001e00e803500a203b404c80fd08021c34a1f81a9000e010a01ac01d00a203b404c96b30801007600e804300da00dc02880ed01320954005803529664e9c34c87c0806b026402880ed00161acc08282550086137c29782d3009a051c0a580df000e0b4c179831c803b01b401b805101da0264005801d09be14bc0d48369009e00d200ec05101da002c04c94b30e760072023c04706be0e1c7a5406d813200040434037813201ac017865f013201ac02880ed067a021c04c806b008200dc1c9838f035e06b41c281b100a203b4074870d0e0e05f4284804d2932))) (q (ReplayFast.packedGroup 5 0x5600080f7291e03e2005c001015604f405e8009001e005400d80f7001609ac169401b80060004099808d003611b4050401b802a005e0048265267e000411340158012005400b9628802b000c004801b0016099404b80010ce602741568171263a041c00780ab027a02f494f825b011a04cc153801506ee54642b1803908da089a00dc001011a002408a857f19761c041134013803600740098001010a03e407b80af0012000c00780d904721e7c03d8e250c2204dc01680e5008605840db923b003e0db40c3401f87ae146200ec0850012006c00080f90006036411c879f25e2184409b401b8026003c0008043011a1c340c34013810a0024005c00101ee03e40f2808d001602f40be8e2505bd002e0008133011a03dc07c807703ca000cae08e25003605f2004c00900161a9484240098026008c004818b00161a947f940098012002c3528f0680270024000802301f203dc0f288070d4a002e000800901f203dc83b8f010046062c0c88fed03ca3f0a004c00300020024002846d04290026000821500261a7c3529098800b00040048fed00460014000801f003900260028023000200240058025208d002e001809d012e003c00092ed015604f40ba800a801300240104025800241dc00081931f85007e0c69076803b00048234005800a00040018477003a000483c86a3044e4ba483d401d8002009c811801f000a036419f800f01be00a4142840b01ce04cc01c802502c248f46f3825b054a19e401d83c90b9600745a740258002001406c802700520a14073802507f500a60028001000611dc3088082804f000c000800501b218a423b81eb07e2186405d80010266143420f40258126001a010c0011e0100260008009010a001406c4009801e010c01080011fda021400080f701f2079400440218042008e0078042804300040c59076803f1c0c003401d8a260db48fd811b0a0d005612d920f05520ddc140400f81c600040078003025a005407b808d00be007411c80d90f3e01ec0168021003e0da41b1870300461b2c0b4815480470004007801d047200541b493fd000603dc06c807b06c6103c09680211c4a008c22f86a50121008e0718001002a0d8c1b4800f01ee000c096801d01b208e43cf8021003e0cfc09040218006000400e800f00be03dc06c807b0266023400a80c300371c240b7401582b6000a005c00b0071004e000808d002a04ac08e8013003a010c348936f0cf21c043868023004a006c3b881e303c20d4c02b401b8042009c9838151003614f40c4818d27de3d7a013c39f006e1c9443087d12bbe0d4c5548b190e6a2d92010c39f0042009c5818c8b0e6a) (q (ReplayFast.packedGroup 3 0x47c00c82e102f2007a00dc007055200cc18b86da80331b6c14e946d09f608dc34f8fca8027005c00a800b0026000407b8f011e123c146678cd4802f000409196290011005600a86a70009005600580150002006402440158022002c0228265001100460048003002a001c00b87010062003c02180010266025c93d846d08e6007400d800b0042354c3fe817902ee0e240c280f505220b34407833506ee0f4495d802b002208dc28d8fc48043003c0048003002a005c021846d000a007400d801f8d3e1ee200ec265267d00560098009000203dc780801500f63bfc2558f0921a6036200dc001011a048c3868691044d) (ReplayFast.packedGroup 1 0x8015002e081c0018013000e027404b80170022002c004865f005e003c000847308da001402187010036039c30d800d0082099438687070ce6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36134 : (runProg 6 (evenMask 217) (s36134,get4 s36134 0) p36134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h24 h39 h56 h62 h64 h72 h79 h80 h84 h88 h102 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s36134 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,Z7318,(R u1 Z3 1)⟩,⟨(R Z931 u84 84),Z4655,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5571,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z6412,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z130 65),Z4072,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨(R Z1142 u88 88),Z5016,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5778,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6594,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4264 u84 84),(R (R Z7617 u64 64) u108 108),(R u65 Z434 65)⟩,⟨Z1355,Z5178,Z1355,Z1355⟩,⟨Z2171,Z6078,Z2171,Z2171⟩,⟨(R u124 Z3083 124),(R (R Z6785 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z565,Z4447,(R Z7797 u108 108),Z565⟩,⟨(R u93 Z1489 93),Z5426,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z6252,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3430,(R Z7030 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,(R (R Z7402 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z984 u84 84),Z4909,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1765,Z5611,Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6444,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z185 72),Z4099,(R (R Z7484 u16 16) u80 80),(R u72 Z185 72)⟩,⟨Z1193,(R (R Z5079 u84 84) u102 102),Z1193,Z1193⟩,⟨Z1947,Z5968,Z1947,Z1947⟩,⟨(R u56 Z2852 56),(R Z6630 u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z478,(R Z4296 u84 84),(R Z7711 u64 64),Z478⟩,⟨Z1385,(R Z5330 u84 84),Z1385,Z1385⟩,⟨Z2204,Z6120,Z2204,Z2204⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6807,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4487,(R Z7824 u108 108),(R Z612 u80 80)⟩,⟨(R u29 Z1505 29),Z5454,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3491,Z7139,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3843,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨(R u24 Z1002 24),Z4954,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1822,(R Z5663 u102 102),Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z6528,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4140,(R Z7521 u64 64),(R Z270 u8 8)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5103,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u39 Z2031 39),(R Z6004 u108 108),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u62 Z2965 62),Z6668,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z504,Z4341,Z7742,Z504⟩,⟨Z1414,(R (R Z5354 u84 84) u102 102),Z1414,Z1414⟩,⟨Z2241,Z6162,Z2241,Z2241⟩,⟨(R u124 Z3296 124),Z6840,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z714,Z4526,Z714,Z714⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5493,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6330 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3585,(R (R Z7193 u16 16) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R (R Z7449 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),(R Z4982 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,(R Z5718 u102 102),Z1838,Z1838⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6560,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u72 Z329 72),Z4168,(R Z7565 u64 64),(R u72 Z329 72)⟩,⟨Z1329,Z5138,Z1329,Z1329⟩,⟨(R u109 Z2116 109),Z6038,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3029 124),Z6734,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u15 Z530 15),Z4403,(R Z7769 u108 108),(R u15 Z530 15)⟩,⟨(R u124 Z1446 124),(R (R Z5384 u84 84) u102 102),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2306 45),Z6204,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3335,(R Z6865 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4571,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u24 Z1611 24),Z5531,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2513 113),Z6368,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3642,Z7284,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,Z7347,(R u1 Z14 1)⟩,⟨Z936,Z4672,Z936,Z936⟩,⟨Z1730,Z5587,Z1730,Z1730⟩,⟨(R u113 Z2550 113),Z6420,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z162 u8 8),Z4078,(R (R (R Z7471 u16 16) u80 80) u108 108),(R Z162 u8 8)⟩,⟨Z1146,(R Z5024 u102 102),Z1146,Z1146⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5801 u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2831,(R Z6602 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z447 65),(R Z4270 u84 84),(R Z7631 u64 64),(R u65 Z447 65)⟩,⟨Z1359,(R Z5314 u84 84),Z1359,Z1359⟩,⟨(R Z2183 u108 108),Z6086,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3091 124),(R (R Z6789 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z573,Z4451,(R (R Z7802 u64 64) u108 108),Z573⟩,⟨(R u93 Z1493 93),Z5433,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6264,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3454,(R (R Z7073 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,(R (R Z7406 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u24 Z990 24),Z4915,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1789,(R Z5619 u102 102),Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z6498,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4118,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z200 1)⟩,⟨(R Z1197 u88 88),(R Z5087 u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z1978 39),Z5976,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6640 u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z489,Z4314,Z7718,Z489⟩,⟨Z1394,(R Z5335 u84 84),Z1394,Z1394⟩,⟨(R Z2211 u47 47),Z6132,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3211,(R Z6811 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4495,(R Z7836 u64 64),(R (R Z616 u80 80) u108 108)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5459,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z6306 u16 16) u80 80),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3498,(R Z7153 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3855,(R (R (R Z7437 u16 16) u80 80) u108 108),(R u65 Z64 65)⟩,⟨(R u24 Z1006 24),Z4960,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1826,(R Z5673 u102 102),Z1826,Z1826⟩,⟨(R u56 Z2647 56),Z6536,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z281,Z4146,Z7533,Z281⟩,⟨(R u93 Z1286 93),Z5108,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6014,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z2986 124),Z6680,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z508,Z4351,(R Z7748 u108 108),Z508⟩,⟨Z1419,(R Z5363 u84 84),Z1419,Z1419⟩,⟨Z2247,(R (R Z6176 u16 16) u80 80),Z2247,Z2247⟩,⟨(R (R Z3314 u120 120) u126 126),Z6844,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R Z720 u80 80),Z4532,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1566 29),Z5509,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2497 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3613,(R (R Z7197 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,(R (R Z7453 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u24 Z1096 24),Z4991,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1850,Z5732,Z1850,Z1850⟩,⟨(R u56 Z2750 56),Z6570,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 Z383 72),Z4172,(R Z7581 u108 108),(R u72 Z383 72)⟩,⟨Z1341,Z5143,Z1341,Z1341⟩,⟨Z2136,Z6048,Z2136,Z2136⟩,⟨(R u124 Z3033 124),(R Z6757 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z542,Z4422,Z7774,Z542⟩,⟨(R u124 Z1455 124),(R Z5398 u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2315 109),Z6212,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,(R Z6873 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4595 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u88 88),Z5537,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2517 113),Z6382,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3651,(R (R Z7297 u16 16) u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,Z7362,(R u65 Z19 65)⟩,⟨Z959,Z4691,Z959,Z959⟩,⟨Z1737,Z5598,Z1737,Z1737⟩,⟨(R u113 Z2554 113),Z6428,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z166 u8 8),Z4083,(R (R Z7475 u16 16) u80 80),(R Z166 u8 8)⟩,⟨(R u24 Z1155 24),Z5041,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1931,Z5842,Z1931,Z1931⟩,⟨(R (R Z2837 u103 103) u120 120),Z6610,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z462,(R (R Z4278 u84 84) u102 102),Z7692,Z462⟩,⟨Z1368,(R (R Z5318 u84 84) u102 102),Z1368,Z1368⟩,⟨Z2187,Z6094,Z2187,Z2187⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6793,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z580,Z4468,Z7808,Z580⟩,⟨(R u93 Z1497 93),Z5438,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),Z6272,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3460,(R (R Z7078 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨(R u24 Z994 24),(R Z4939 u84 84),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1813 u103 103),Z5638,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),(R Z6506 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4128 u84 84),Z7496,(R u65 Z226 65)⟩,⟨(R u24 Z1203 24),Z5091,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u39 Z1989 39),Z5988,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2927 113),(R Z6648 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z496,Z4319,(R Z7729 u64 64),Z496⟩,⟨Z1406,(R Z5342 u84 84),Z1406,Z1406⟩,⟨Z2232,Z6140,Z2232,Z2232⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z6817 u64 64),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4512,(R Z7850 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z5467,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6314 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3517,Z7174,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R (R Z7441 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1042,Z4968,Z1042,Z1042⟩,⟨Z1830,Z5693,Z1830,Z1830⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6544 u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z290,Z4152,(R Z7547 u108 108),Z290⟩,⟨Z1304,Z5117,Z1304,Z1304⟩,⟨(R u56 Z2047 56),Z6022,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2997 u126 126),Z6696,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z512,Z4374,(R (R Z7753 u64 64) u108 108),Z512⟩,⟨Z1427,(R Z5368 u84 84),Z1427,Z1427⟩,⟨Z2255,Z6184,Z2255,Z2255⟩,⟨Z3320,Z6850,Z3320,Z3320⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4551,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1580 93),Z5515,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3619,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3923,(R (R Z7457 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u24 Z1107 24),Z4997,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1857,Z5742,Z1857,Z1857⟩,⟨(R (R Z2783 u102 102) u120 120),Z6578,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4254 u84 84),Z7585,(R (R u72 Z401 72) u80 80)⟩,⟨Z1346,Z5151,Z1346,Z1346⟩,⟨Z2150,Z6060,Z2150,Z2150⟩,⟨Z3038,Z6768,Z3038,Z3038⟩⟩,⟨⟨Z554,Z4429,(R (R Z7781 u64 64) u108 108),Z554⟩,⟨(R u29 Z1469 29),(R Z5411 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z6224,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3370,(R (R Z6936 u16 16) u80 80),Z3370,Z3370⟩⟩,⟨⟨Z905,(R Z4602 u102 102),Z905,Z905⟩,⟨(R (R Z1658 u80 80) u88 88),Z5546,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2522,Z6390,Z2522,Z2522⟩,⟨Z3675,(R (R Z7301 u16 16) u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,Z7384,(R u65 Z23 65)⟩,⟨Z980,Z4708,Z980,Z980⟩,⟨(R Z1760 u102 102),Z5603,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2558 113),Z6436,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z176,(R Z4088 u102 102),(R (R Z7479 u16 16) u80 80),Z176⟩,⟨Z1186,(R Z5074 u84 84),Z1186,Z1186⟩,⟨Z1942,Z5958,Z1942,Z1942⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6618,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z473,(R Z4288 u84 84),(R Z7704 u64 64),Z473⟩,⟨Z1380,(R Z5326 u84 84),Z1380,Z1380⟩,⟨Z2193,(R (R Z6110 u16 16) u80 80),Z2193,Z2193⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6801,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z593,Z4476,(R Z7818 u108 108),Z593⟩,⟨(R u29 Z1501 29),Z5447,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),Z6284,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3465,Z7091,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R (R Z7417 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z998,(R (R Z4943 u84 84) u102 102),Z998,Z998⟩,⟨Z1818,(R Z5654 u102 102),Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6518,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z4134,(R Z7515 u108 108),Z247⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5096,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R (R u39 Z1998 39) u47 47),Z5996,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2946,Z6658,Z2946,Z2946⟩⟩,⟨⟨Z500,Z4326,Z7736,Z500⟩,⟨Z1410,(R Z5347 u84 84),Z1410,Z1410⟩,⟨(R Z2237 u108 108),Z6148,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3259,Z6833,Z3259,Z3259⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4516,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R Z1552 u126 126),(R Z5475 u102 102),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R Z6322 u16 16) u80 80) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3572,(R Z7187 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R (R Z7445 u16 16) u80 80),Z88⟩,⟨Z1065,Z4978,Z1065,Z1065⟩,⟨Z1834,Z5710,Z1834,Z1834⟩,⟨(R u113 Z2713 113),Z6552,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4163,Z7553,(R u39 (R u15 Z315 15) 39)⟩,⟨Z1322,Z5127,Z1322,Z1322⟩,⟨(R u45 Z2084 45),Z6030,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3020 u60 60),(R Z6706 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z522,Z4383,Z7759,Z522⟩,⟨Z1440,(R Z5376 u84 84),Z1440,Z1440⟩,⟨(R Z2266 u60 60),Z6196,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3327,(R Z6856 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z830,Z4562,Z830,Z830⟩,⟨(R u93 Z1592 93),Z5522,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),Z6360,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3635,(R Z7247 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4060 u84 84),(R (R Z7462 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1128,Z5006,Z1128,Z1128⟩,⟨(R Z1866 u108 108),Z5768,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2787,Z6586,Z2787,Z2787⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z4260 u84 84),Z7606,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1350,(R Z5159 u102 102),Z1350,Z1350⟩,⟨Z2157,Z6068,Z2157,Z2157⟩,⟨Z3051,(R (R Z6780 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨(R Z561 u79 79),(R Z4434 u102 102),Z7787,(R Z561 u79 79)⟩,⟨(R u93 Z1485 93),Z5421,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3410,(R (R Z6944 u16 16) u80 80),Z3410,Z3410⟩⟩,⟨⟨Z926,(R Z4620 u102 102),Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5554 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6398 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3684,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R Z7319 u64 64),(R u1 Z8 1)⟩,⟨(R Z932 u84 84),Z4656,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1712,Z5572,Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z6414,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z139,Z4074,(R (R (R Z7468 u16 16) u80 80) u108 108),Z139⟩,⟨(R Z1143 u88 88),Z5020,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1880 45),Z5782,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u39 Z2801 39),Z6596,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4266 u84 84),Z7618,(R u65 Z440 65)⟩,⟨Z1356,Z5182,Z1356,Z1356⟩,⟨Z2179,Z6080,Z2179,Z2179⟩,⟨(R u124 Z3085 124),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z567,Z4448,(R Z7798 u108 108),Z567⟩,⟨(R u93 Z1490 93),Z5430,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z6256,Z2329,Z2329⟩,⟨Z3434,(R (R Z7068 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R (R Z7403 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z985 u84 84),Z4910,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u39 Z1770 39),Z5612,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2578 49),(R Z6446 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z191 u84 84),Z4100,(R (R (R Z7485 u16 16) u64 64) u80 80),(R Z191 u84 84)⟩,⟨Z1194,(R Z5081 u84 84),Z1194,Z1194⟩,⟨Z1948,(R (R Z5970 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z6632 u108 108),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z483,(R Z4310 u84 84),(R Z7713 u108 108),Z483⟩,⟨Z1386,(R (R Z5331 u84 84) u102 102),Z1386,Z1386⟩,⟨Z2205,Z6126,Z2205,Z2205⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6808,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4488,(R (R Z7826 u64 64) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1506 29),(R Z5455 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2411 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3493,(R Z7145 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3850,(R (R Z7434 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1003,Z4955,Z1003,Z1003⟩,⟨Z1823,Z5666,Z1823,Z1823⟩,⟨(R u113 Z2616 113),(R Z6530 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z273 u8 8),Z4142,Z7525,(R Z273 u8 8)⟩,⟨Z1254,Z5104,Z1254,Z1254⟩,⟨(R u39 Z2032 39),Z6008,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2970 u60 60),(R Z6672 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z505,Z4342,Z7743,Z505⟩,⟨Z1415,(R Z5357 u84 84),Z1415,Z1415⟩,⟨Z2243,Z6164,Z2243,Z2243⟩,⟨(R u124 Z3297 124),(R Z6841 u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z715,Z4527,Z715,Z715⟩,⟨(R u29 Z1557 29),Z5494,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3589,(R (R Z7194 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R (R Z7450 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),Z4985,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,(R Z5719 u102 102),Z1845,Z1845⟩,⟨(R u62 Z2742 62),Z6562,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u72 Z332 72),Z4169,Z7578,(R u72 Z332 72)⟩,⟨Z1330,(R Z5139 u102 102),Z1330,Z1330⟩,⟨(R u109 Z2121 109),Z6040,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3030 124),Z6735,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u15 Z531 15),Z4418,Z7770,(R u15 Z531 15)⟩,⟨(R u124 Z1449 124),(R (R Z5385 u84 84) u102 102),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R Z6206 u108 108),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3337,(R (R Z6868 u64 64) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4572,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5533 u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6374 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3644,(R Z7286 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,Z7349,(R u1 Z15 1)⟩,⟨Z941,Z4675,Z941,Z941⟩,⟨Z1733,Z5588,Z1733,Z1733⟩,⟨(R u113 Z2551 113),(R Z6422 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z163 u8 8),Z4079,(R (R (R Z7472 u16 16) u80 80) u108 108),(R Z163 u8 8)⟩,⟨(R Z1147 u88 88),(R Z5028 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1925,(R Z5806 u102 102),Z1925,Z1925⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6604 u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z455,(R Z4274 u84 84),Z7688,Z455⟩,⟨Z1360,(R Z5315 u84 84),Z1360,Z1360⟩,⟨(R Z2184 u108 108),Z6088,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3093 124),(R (R Z6790 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z574,Z4452,Z7803,Z574⟩,⟨(R u93 Z1494 93),(R Z5434 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),(R Z6266 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3455,(R (R Z7074 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R (R Z7407 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z991,Z4916,Z991,Z991⟩,⟨Z1799,(R Z5620 u102 102),Z1799,Z1799⟩,⟨(R u49 Z2588 49),Z6500,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4119,Z7490,(R u1 Z201 1)⟩,⟨(R Z1198 u88 88),Z5088,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z1983 39),Z5978,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2895 49),(R Z6642 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z491,Z4316,Z7719,Z491⟩,⟨Z1395,(R Z5339 u84 84),Z1395,Z1395⟩,⟨(R Z2212 u47 47),Z6134,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6812,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4496,(R Z7839 u64 64),(R (R Z617 u80 80) u108 108)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5463,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6308 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3500,(R (R Z7157 u64 64) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3856,(R (R Z7438 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u24 Z1007 24),Z4961,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1827,(R Z5674 u102 102),Z1827,Z1827⟩,⟨(R Z2652 u60 60),Z6538,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u72 Z284 72),Z4147,Z7537,(R u72 Z284 72)⟩,⟨(R u93 Z1287 93),Z5110,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6016,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2987 124),Z6690,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z509,Z4352,(R Z7749 u108 108),Z509⟩,⟨Z1421,(R (R Z5364 u84 84) u102 102),Z1421,Z1421⟩,⟨Z2249,Z6178,Z2249,Z2249⟩,⟨Z3317,(R Z6847 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z721 u80 80),Z4535,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5510,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2498 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3614,(R (R Z7198 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3884,(R (R (R Z7454 u16 16) u80 80) u108 108),(R u1 Z103 1)⟩,⟨(R u24 Z1098 24),(R Z4993 u102 102),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1851,Z5733,Z1851,Z1851⟩,⟨(R u62 Z2754 62),Z6572,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u72 Z386 72),Z4186,Z7582,(R u72 Z386 72)⟩,⟨Z1342,Z5147,Z1342,Z1342⟩,⟨Z2138,Z6050,Z2138,Z2138⟩,⟨(R u124 Z3034 124),Z6761,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z546,Z4424,(R Z7776 u108 108),Z546⟩,⟨(R u124 Z1458 124),(R Z5402 u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2316 109),Z6216,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3355,(R Z6877 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z883,(R Z4596 u102 102),Z883,Z883⟩,⟨(R Z1655 u80 80),Z5541,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2518 113),Z6384,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3671,(R (R Z7298 u16 16) u80 80),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R Z7370 u108 108),(R u65 Z20 65)⟩,⟨Z960,Z4692,Z960,Z960⟩,⟨Z1753,(R Z5599 u102 102),Z1753,Z1753⟩,⟨(R u113 Z2555 113),Z6430,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z167 u8 8),(R Z4085 u102 102),(R (R Z7476 u16 16) u80 80),(R Z167 u8 8)⟩,⟨(R u24 Z1158 24),Z5042,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1936,Z5846,Z1936,Z1936⟩,⟨(R (R Z2838 u103 103) u120 120),Z6612,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z466,(R (R Z4280 u84 84) u102 102),(R Z7696 u64 64),Z466⟩,⟨Z1369,(R Z5320 u84 84),Z1369,Z1369⟩,⟨(R Z2188 u108 108),(R Z6098 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6795,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z581,Z4471,(R Z7811 u64 64),Z581⟩,⟨(R u93 Z1498 93),Z5442,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6276,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3462,(R (R Z7080 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R (R Z7412 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u24 Z995 24),(R Z4940 u84 84),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1814 u103 103),Z5642,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),(R Z6508 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4130,Z7497,(R u65 Z227 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5092,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u39 Z1990 39),Z5990,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2928 113),(R (R Z6650 u64 64) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z497,Z4322,(R Z7731 u64 64),Z497⟩,⟨Z1407,(R (R Z5343 u84 84) u102 102),Z1407,Z1407⟩,⟨Z2233,(R Z6142 u108 108),Z2233,Z2233⟩,⟨Z3242,Z6829,Z3242,Z3242⟩⟩,⟨⟨Z671,Z4513,Z671,Z671⟩,⟨(R u93 Z1531 93),Z5468,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2469,(R (R Z6316 u16 16) u80 80),Z2469,Z2469⟩,⟨Z3519,Z7175,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R (R Z7442 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),Z4969,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z5697,Z1831,Z1831⟩,⟨Z2681,Z6546,Z2681,Z2681⟩⟩,⟨⟨(R Z298 u102 102),(R Z4155 u102 102),(R Z7550 u108 108),(R Z298 u102 102)⟩,⟨Z1307,Z5121,Z1307,Z1307⟩,⟨(R u72 Z2074 72),Z6024,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2999,(R Z6698 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z513 15),Z4378,Z7754,(R u15 Z513 15)⟩,⟨Z1430,(R Z5372 u84 84),Z1430,Z1430⟩,⟨(R Z2263 u60 60),Z6190,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3323,Z6851,Z3323,Z3323⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4552,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1581 93),Z5516,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6350,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3620,Z7202,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4050,(R (R Z7459 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u24 Z1108 24),Z5002,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1860,Z5746,Z1860,Z1860⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6580,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4256 u84 84),(R Z7587 u64 64),(R (R u72 Z402 72) u88 88)⟩,⟨Z1347,Z5152,Z1347,Z1347⟩,⟨Z2151,Z6062,Z2151,Z2151⟩,⟨Z3042,(R Z6772 u108 108),Z3042,Z3042⟩⟩,⟨⟨Z558,Z4430,Z7782,Z558⟩,⟨(R u29 Z1473 29),Z5418,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),Z6228,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3372,(R (R Z6937 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z906,(R Z4603 u102 102),Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5550,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),Z6392,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3677,(R (R Z7302 u16 16) u80 80),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R Z7391 u64 64),(R u65 Z24 65)⟩,⟨Z981,(R Z4905 u84 84),Z981,Z981⟩,⟨(R Z1761 u102 102),Z5607,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2574,Z6438,Z2574,Z2574⟩⟩,⟨⟨(R u72 Z178 72),Z4094,(R (R Z7480 u16 16) u80 80),(R u72 Z178 72)⟩,⟨Z1187,(R Z5075 u84 84),Z1187,Z1187⟩,⟨Z1943,Z5962,Z1943,Z1943⟩,⟨(R u56 Z2846 56),Z6620,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z475,(R Z4292 u84 84),(R Z7705 u108 108),Z475⟩,⟨Z1381,(R Z5327 u84 84),Z1381,Z1381⟩,⟨Z2197,(R (R Z6112 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6802,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z594,(R Z4479 u102 102),(R Z7819 u108 108),Z594⟩,⟨(R u29 Z1502 29),Z5448,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z6286,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3467,(R Z7094 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R (R Z7418 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z999,(R Z4946 u84 84),Z999,Z999⟩,⟨Z1819,Z5657,Z1819,Z1819⟩,⟨(R u113 Z2612 113),Z6520,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z256,Z4135,Z7516,Z256⟩,⟨(R u24 Z1212 24),Z5097,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R u39 Z1999 39) u47 47),Z5998,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u62 Z2952 62),Z6660,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z501,Z4331,Z7737,Z501⟩,⟨Z1411,(R Z5351 u84 84),Z1411,Z1411⟩,⟨(R Z2238 u108 108),Z6150,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3260,Z6834,Z3260,Z3260⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4518 u102 102),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1553,(R Z5476 u102 102),Z1553,Z1553⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R (R Z6324 u16 16) u80 80) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3575,(R (R Z7188 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z4979,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,Z5711,Z1835,Z1835⟩,⟨(R u113 Z2714 113),Z6554,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u39 Z316 39),Z4164,(R Z7556 u64 64),(R u39 Z316 39)⟩,⟨Z1323,Z5132,Z1323,Z1323⟩,⟨(R u45 Z2090 45),Z6032,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z3023 u60 60),(R Z6708 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4386 u102 102),(R Z7762 u64 64),(R u15 Z524 15)⟩,⟨Z1442,(R Z5377 u84 84),Z1442,Z1442⟩,⟨(R Z2267 u60 60),Z6198,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3328,Z6857,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4564,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),(R Z5523 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),Z6362,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3637,Z7252,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R (R Z7463 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1138,Z5007,Z1138,Z1138⟩,⟨(R Z1868 u108 108),Z5769,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2792 56),Z6588,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z406,(R Z4261 u84 84),Z7608,Z406⟩,⟨Z1352,(R Z5160 u102 102),Z1352,Z1352⟩,⟨Z2158,Z6070,Z2158,Z2158⟩,⟨(R u124 Z3079 124),(R (R Z6782 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z562,(R Z4436 u102 102),(R Z7790 u64 64),Z562⟩,⟨(R u93 Z1486 93),(R Z5422 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z6238,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3413,(R Z6958 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z927,Z4651,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5558 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),Z6406,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3706,Z7309,Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3721,Z7345,(R u1 Z9 1)⟩,⟨(R Z933 u84 84),Z4670,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1723,Z5576,Z1723,Z1723⟩,⟨(R u49 Z2532 49),Z6416,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z141,Z4075,(R (R (R Z7469 u16 16) u80 80) u108 108),Z141⟩,⟨(R Z1144 u88 88),(R Z5022 u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5796 u102 102),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u39 Z2807 39),(R Z6598 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4267 u84 84),(R Z7622 u64 64),(R u65 Z441 65)⟩,⟨Z1357,Z5186,Z1357,Z1357⟩,⟨Z2180,Z6082,Z2180,Z2180⟩,⟨(R u124 Z3087 124),(R (R Z6787 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z568,Z4449,(R Z7799 u108 108),Z568⟩,⟨(R u93 Z1491 93),Z5431,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z6258,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3451,(R (R Z7069 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u65 Z29 65)⟩,⟨(R Z986 u84 84),Z4911,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u39 Z1782 39),Z5616,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2579 49),Z6494,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z194,Z4103,(R (R Z7486 u16 16) u80 80),Z194⟩,⟨(R Z1195 u88 88),(R Z5082 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1949,(R (R Z5972 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z6636 u108 108),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z486,(R Z4312 u84 84),(R Z7716 u108 108),Z486⟩,⟨Z1388,(R Z5333 u84 84),Z1388,Z1388⟩,⟨Z2209,Z6128,Z2209,Z2209⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6809,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4490,(R (R Z7831 u64 64) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5457,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2420 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3495,Z7146,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3852,(R (R Z7435 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z1004,Z4956,Z1004,Z1004⟩,⟨Z1824,Z5667,Z1824,Z1824⟩,⟨(R u113 Z2617 113),(R Z6532 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z275 72),Z4143,(R Z7530 u64 64),(R u72 Z275 72)⟩,⟨(R u29 Z1255 29),Z5105,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6010,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z2975 124),Z6674,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z506,Z4347,Z7744,Z506⟩,⟨Z1416,(R Z5358 u84 84),Z1416,Z1416⟩,⟨Z2244,Z6170,Z2244,Z2244⟩,⟨Z3300,Z6842,Z3300,Z3300⟩⟩,⟨⟨(R Z718 u80 80),Z4528,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),Z5498,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2492 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3591,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R (R Z7451 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1091,Z4986,Z1091,Z1091⟩,⟨Z1847,(R Z5720 u102 102),Z1847,Z1847⟩,⟨(R u62 (R u56 Z2748 56) 62),Z6564,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4170,Z7579,(R (R Z352 u79 79) u103 103)⟩,⟨Z1333,Z5141,Z1333,Z1333⟩,⟨(R u109 Z2122 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3031 124),Z6748,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z536,Z4419,Z7771,Z536⟩,⟨Z1451,(R (R Z5389 u84 84) u102 102),Z1451,Z1451⟩,⟨(R u109 Z2313 109),(R Z6208 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,Z6869,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4587,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1645,Z5535,Z1645,Z1645⟩,⟨(R u113 Z2515 113),(R Z6376 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3647,(R Z7291 u64 64),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3730,(R Z7352 u64 64),(R u1 Z16 1)⟩,⟨Z944,Z4676,Z944,Z944⟩,⟨Z1735,(R Z5589 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2552 113),(R Z6424 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z164 u8 8),Z4080,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R Z164 u8 8)⟩,⟨Z1148,Z5036,Z1148,Z1148⟩,⟨Z1927,(R Z5810 u102 102),Z1927,Z1927⟩,⟨(R Z2835 u120 120),Z6606,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z459,(R Z4276 u84 84),Z7689,Z459⟩,⟨Z1362,(R Z5316 u84 84),Z1362,Z1362⟩,⟨(R Z2185 u108 108),Z6090,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3096 124),(R (R Z6791 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z575,Z4466,Z7804,Z575⟩,⟨(R u93 Z1495 93),Z5436,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),(R Z6268 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3456,(R (R (R Z7075 u16 16) u80 80) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R (R Z7408 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z992,Z4920,Z992,Z992⟩,⟨Z1800,(R Z5624 u102 102),Z1800,Z1800⟩,⟨(R u49 Z2589 49),Z6502,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z218 u13 13),Z4120,(R Z7494 u108 108),(R Z218 u13 13)⟩,⟨(R Z1199 u88 88),Z5089,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z1984 39),Z5980,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2907 49),(R Z6644 u108 108),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z492,Z4317,Z7723,Z492⟩,⟨Z1396,(R Z5340 u84 84),Z1396,Z1396⟩,⟨Z2229,Z6136,Z2229,Z2229⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6813,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4510,(R Z7845 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5464 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6310 u16 16) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3505,(R Z7162 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3857,(R (R Z7439 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u24 Z1008 24),Z4965,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1828,(R Z5675 u102 102),Z1828,Z1828⟩,⟨(R u124 Z2662 124),Z6540,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z285 72),Z4148,(R Z7538 u64 64),(R u72 Z285 72)⟩,⟨(R u93 Z1292 93),Z5114,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2042 56),Z6018,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z2988 124),Z6692,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z510,Z4366,(R Z7750 u108 108),Z510⟩,⟨Z1424,(R Z5366 u84 84),Z1424,Z1424⟩,⟨Z2251,Z6180,Z2251,Z2251⟩,⟨Z3318,Z6848,Z3318,Z3318⟩⟩,⟨⟨Z722,Z4536,Z722,Z722⟩,⟨(R u29 Z1568 29),Z5511,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2500 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3615,(R (R Z7199 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R (R Z7455 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u24 Z1099 24),Z4995,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1854,Z5737,Z1854,Z1854⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z6574 u108 108),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z392 72),Z4187,Z7583,(R u72 Z392 72)⟩,⟨Z1344,(R Z5148 u102 102),Z1344,Z1344⟩,⟨Z2145,Z6052,Z2145,Z2145⟩,⟨(R u124 Z3035 124),(R Z6763 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z547,Z4426,(R Z7777 u108 108),Z547⟩,⟨(R Z1460 u84 84),(R Z5403 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2317 109),Z6218,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3357,(R Z6882 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z894,(R Z4599 u102 102),Z894,Z894⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5542 u102 102),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z6386,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3672,(R (R Z7299 u16 16) u80 80),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,Z7375,(R u65 Z21 65)⟩,⟨Z962,Z4705,Z962,Z962⟩,⟨Z1758,Z5601,Z1758,Z1758⟩,⟨(R u113 Z2556 113),Z6432,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z172 72),(R Z4086 u102 102),(R (R Z7477 u16 16) u80 80),(R u72 Z172 72)⟩,⟨Z1160,Z5050,Z1160,Z1160⟩,⟨Z1937,Z5954,Z1937,Z1937⟩,⟨(R u56 Z2841 56),Z6614,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z471,(R Z4285 u84 84),Z7697,Z471⟩,⟨Z1370,(R Z5321 u84 84),Z1370,Z1370⟩,⟨Z2189,Z6102,Z2189,Z2189⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z6799 u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z585,Z4472,(R Z7814 u64 64),Z585⟩,⟨(R u93 Z1499 93),Z5443,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),Z6278,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3463,Z7082,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3797,(R (R Z7415 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u24 Z996 24),(R Z4941 u84 84),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1815,Z5646,Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z6512,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4131,Z7498,(R u65 Z233 65)⟩,⟨(R u24 Z1206 24),(R Z5093 u102 102),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u39 Z1993 39),Z5992,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2933 113),Z6654,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z498,Z4324,(R Z7734 u108 108),Z498⟩,⟨Z1408,(R Z5345 u84 84),Z1408,Z1408⟩,⟨Z2235,(R Z6144 u108 108),Z2235,Z2235⟩,⟨Z3245,Z6830,Z3245,Z3245⟩⟩,⟨⟨Z688,Z4514,Z688,Z688⟩,⟨(R u93 Z1532 93),Z5472,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2475,(R (R Z6318 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3563,Z7177,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨(R u29 Z1050 29),(R Z4970 u102 102),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1832,Z5701,Z1832,Z1832⟩,⟨(R u49 Z2682 49),Z6548,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,(R Z4156 u102 102),(R (R Z7551 u64 64) u108 108),Z300⟩,⟨Z1317,Z5122,Z1317,Z1317⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R Z6026 u64 64),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨Z3012,Z6702,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z518 15),Z4381,Z7755,(R u15 Z518 15)⟩,⟨(R Z1437 u60 60),(R (R Z5373 u84 84) u102 102),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2264,Z6192,Z2264,Z2264⟩,⟨Z3324,Z6852,Z3324,Z3324⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R Z4555 u102 102),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1583 93),Z5520,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2507 113),Z6352,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3632,Z7216,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨(R u24 Z1111 24),(R Z5003 u102 102),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1863,(R Z5756 u102 102),Z1863,Z1863⟩,⟨(R (R Z2785 u102 102) u126 126),Z6582,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4257 u84 84),(R Z7596 u64 64),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1348,Z5156,Z1348,Z1348⟩,⟨Z2152,Z6064,Z2152,Z2152⟩,⟨Z3043,(R Z6778 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R Z559 u79 79),Z4431,Z7783,(R Z559 u79 79)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5419,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2321 109),(R Z6232 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3373,(R (R Z6938 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z907,(R Z4604 u102 102),Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5552 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6394,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3680,(R (R Z7303 u16 16) u80 80),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R (R Z7398 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z982,Z4906,Z982,Z982⟩,⟨Z1762,(R Z5608 u102 102),Z1762,Z1762⟩,⟨Z2575,Z6440,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z180 72),Z4096,(R (R Z7481 u16 16) u80 80),(R u72 Z180 72)⟩,⟨Z1191,(R Z5077 u84 84),Z1191,Z1191⟩,⟨Z1945,Z5964,Z1945,Z1945⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6624,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z476,(R Z4293 u84 84),Z7706,Z476⟩,⟨Z1383,(R Z5328 u84 84),Z1383,Z1383⟩,⟨Z2198,Z6114,Z2198,Z2198⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6803,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z599,(R Z4480 u102 102),(R (R Z7822 u64 64) u108 108),Z599⟩,⟨(R u29 Z1503 29),Z5449,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z6288,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3488,Z7137,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R (R Z7419 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u24 Z1000 24),(R Z4947 u84 84),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1820,Z5658,Z1820,Z1820⟩,⟨(R u113 Z2613 113),Z6524,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z264,Z4136,Z7517,Z264⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5101,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6000,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u62 Z2953 62),Z6664,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z502,(R Z4334 u102 102),(R Z7740 u64 64),Z502⟩,⟨Z1412,(R Z5352 u84 84),Z1412,Z1412⟩,⟨(R Z2239 u108 108),Z6154,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3261,Z6835,Z3261,Z3261⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4519 u102 102),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),(R Z5480 u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2485 u80 80),(R (R Z6326 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3581,(R (R Z7191 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,(R (R Z7447 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),Z4980,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,Z5712,Z1836,Z1836⟩,⟨(R u113 Z2719 113),Z6556,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4166,(R Z7560 u64 64),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1327,Z5133,Z1327,Z1327⟩,⟨Z2107,Z6034,Z2107,Z2107⟩,⟨(R u124 Z3026 124),(R Z6710 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u15 Z525 15),Z4401,(R Z7765 u64 64),(R u15 Z525 15)⟩,⟨(R u124 Z1443 124),(R Z5381 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2268 u60 60),Z6200,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3331,(R Z6863 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4568,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1604 u79 79),Z5526,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2511 113),Z6364,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3639,Z7260,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4067,(R (R Z7464 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1139,Z5011,Z1139,Z1139⟩,⟨(R Z1869 u108 108),Z5773,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6590,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4262 u84 84),(R Z7613 u108 108),(R u1 Z408 1)⟩,⟨Z1353,(R Z5164 u102 102),Z1353,Z1353⟩,⟨Z2159,(R Z6074 u108 108),Z2159,Z2159⟩,⟨(R u124 Z3080 124),(R (R Z6783 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z563 u79 79),Z4442,(R Z7793 u64 64),(R Z563 u79 79)⟩,⟨(R u93 Z1487 93),Z5424,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z6240,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3417,(R Z7017 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z929,Z4652,Z929,Z929⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5566,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6408,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3710,Z7311,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3725,(R Z7346 u108 108),(R u1 Z11 1)⟩,⟨Z934,Z4671,Z934,Z934⟩,⟨Z1729,Z5580,Z1729,Z1729⟩,⟨(R u113 Z2549 113),Z6418,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z161,Z4076,(R (R (R Z7470 u16 16) u80 80) u108 108),Z161⟩,⟨(R Z1145 u88 88),(R Z5023 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5797 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2828,(R Z6600 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z446 65),(R Z4268 u84 84),(R Z7626 u64 64),(R u65 Z446 65)⟩,⟨Z1358,(R Z5313 u84 84),Z1358,Z1358⟩,⟨Z2182,Z6084,Z2182,Z2182⟩,⟨(R u124 Z3089 124),(R (R Z6788 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z569,Z4450,(R Z7801 u108 108),Z569⟩,⟨(R u93 Z1492 93),Z5432,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z6262,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3452,(R (R Z7072 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,(R (R Z7405 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z988,(R Z4912 u102 102),Z988,Z988⟩,⟨(R u39 Z1783 39),(R Z5618 u102 102),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2586 49),Z6496,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4104,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z195 1)⟩,⟨(R Z1196 u88 88),(R Z5083 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1950,Z5974,Z1950,Z1950⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z6638 u108 108),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z488,Z4313,(R (R Z7717 u64 64) u108 108),Z488⟩,⟨Z1391,(R Z5334 u84 84),Z1391,Z1391⟩,⟨(R Z2210 u47 47),Z6130,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6810,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z615 u108 108),Z4492,Z7833,(R Z615 u108 108)⟩,⟨(R u29 Z1508 29),Z5458,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,(R (R Z6300 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3496,(R Z7152 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R (R Z7436 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1005,(R Z4957 u102 102),Z1005,Z1005⟩,⟨Z1825,Z5671,Z1825,Z1825⟩,⟨Z2628,Z6534,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z276 72),Z4144,(R Z7532 u108 108),(R u72 Z276 72)⟩,⟨(R u93 Z1281 93),(R Z5106 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2035 39),Z6012,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2976 124),Z6676,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z507,Z4350,(R Z7747 u64 64),Z507⟩,⟨Z1418,(R Z5362 u84 84),Z1418,Z1418⟩,⟨Z2246,(R (R Z6174 u16 16) u80 80),Z2246,Z2246⟩,⟨(R u124 Z3309 124),Z6843,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4531,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5502,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2494 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3596,(R (R Z7196 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨Z1095,Z4990,Z1095,Z1095⟩,⟨Z1848,(R Z5724 u102 102),Z1848,Z1848⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6566 u64 64),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u72 Z380 72),Z4171,Z7580,(R u72 Z380 72)⟩,⟨Z1335,Z5142,Z1335,Z1335⟩,⟨Z2133,Z6046,Z2133,Z2133⟩,⟨(R u124 Z3032 124),(R (R Z6749 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z541,Z4420,Z7772,Z541⟩,⟨(R u124 Z1452 124),(R Z5397 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2314 109),Z6210,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,Z6870,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4588,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5536,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6378,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3649,(R (R Z7296 u16 16) u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R Z7361 u64 64),(R u1 Z18 1)⟩,⟨Z957,Z4690,Z957,Z957⟩,⟨Z1736,Z5593,Z1736,Z1736⟩,⟨(R u113 Z2553 113),Z6426,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z165,Z4082,(R (R Z7474 u16 16) u80 80),Z165⟩,⟨(R u24 Z1154 24),Z5037,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1928,Z5838,Z1928,Z1928⟩,⟨(R (R Z2836 u103 103) u120 120),Z6608,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z460,(R (R Z4277 u84 84) u102 102),(R Z7690 u108 108),Z460⟩,⟨Z1363,(R Z5317 u84 84),Z1363,Z1363⟩,⟨(R Z2186 u108 108),Z6092,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z579,Z4467,(R Z7807 u64 64),Z579⟩,⟨(R u93 Z1496 93),Z5437,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6270,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3458,(R (R Z7077 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3774,(R (R Z7409 u16 16) u80 80),Z35⟩,⟨Z993,(R Z4938 u84 84),Z993,Z993⟩,⟨(R Z1812 u103 103),Z5633,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),Z6504,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4126 u84 84),Z7495,(R u65 Z221 65)⟩,⟨Z1200,Z5090,Z1200,Z1200⟩,⟨(R u39 Z1987 39),Z5986,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2921 113),(R Z6646 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z495,Z4318,(R Z7726 u64 64),Z495⟩,⟨Z1400,(R Z5341 u84 84),Z1400,Z1400⟩,⟨Z2230,Z6138,Z2230,Z2230⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6815,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4511,(R Z7847 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z5466,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z6312 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3506,(R (R Z7173 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R (R Z7440 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1009,Z4966,Z1009,Z1009⟩,⟨Z1829,(R Z5679 u102 102),Z1829,Z1829⟩,⟨(R u124 Z2668 124),(R Z6542 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u72 Z287 72),Z4151,(R Z7546 u108 108),(R u72 Z287 72)⟩,⟨(R u93 Z1293 93),Z5116,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2044 56),Z6020,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2992,Z6694,Z2992,Z2992⟩⟩,⟨⟨Z511,Z4370,(R Z7752 u108 108),Z511⟩,⟨Z1425,(R Z5367 u84 84),Z1425,Z1425⟩,⟨Z2253,Z6182,Z2253,Z2253⟩,⟨Z3319,(R Z6849 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4550,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5512 u102 102),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2502 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3618,(R (R Z7200 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R (R Z7456 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1105,Z4996,Z1105,Z1105⟩,⟨Z1856,Z5738,Z1856,Z1856⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6576 u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4188,Z7584,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1345,Z5150,Z1345,Z1345⟩,⟨Z2146,Z6058,Z2146,Z2146⟩,⟨Z3037,(R (R Z6764 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z548,Z4428,(R Z7778 u108 108),Z548⟩,⟨(R u29 Z1468 29),(R Z5407 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z6220,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,(R (R Z6932 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z904,(R Z4600 u102 102),Z904,Z904⟩,⟨(R (R Z1657 u80 80) u88 88),Z5545,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z6388,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3674,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R (R Z7382 u64 64) u108 108),(R u65 Z22 65)⟩,⟨Z979,Z4707,Z979,Z979⟩,⟨(R Z1759 u102 102),Z5602,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2557 113),Z6434,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4087 u102 102),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u72 Z174 72)⟩,⟨Z1167,(R Z5073 u84 84),Z1167,Z1167⟩,⟨Z1940,Z5956,Z1940,Z1940⟩,⟨(R u56 Z2843 56),Z6616,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z472,(R Z4286 u84 84),(R Z7698 u108 108),Z472⟩,⟨Z1376,(R Z5322 u84 84),Z1376,Z1376⟩,⟨Z2191,Z6106,Z2191,Z2191⟩,⟨(R u124 (R Z3104 u108 108) 124),Z6800,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4475,(R Z7816 u64 64),(R Z588 u16 16)⟩,⟨Z1500,(R Z5445 u102 102),Z1500,Z1500⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6282,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3464,Z7089,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R (R (R Z7416 u16 16) u80 80) u108 108),(R u1 Z39 1)⟩,⟨Z997,(R Z4942 u84 84),Z997,Z997⟩,⟨(R Z1817 u103 103),Z5653,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),Z6516,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z4132,(R Z7500 u64 64),Z244⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5095,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u39 Z1996 39),Z5994,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2942,Z6656,Z2942,Z2942⟩⟩,⟨⟨Z499,Z4325,Z7735,Z499⟩,⟨Z1409,(R Z5346 u84 84),Z1409,Z1409⟩,⟨(R Z2236 u108 108),Z6146,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3258,(R Z6832 u108 108),Z3258,Z3258⟩⟩,⟨⟨Z689,Z4515,Z689,Z689⟩,⟨(R u93 Z1534 93),(R Z5474 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2482 u108 108),(R (R Z6320 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3566,(R Z7181 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R (R Z7444 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u29 Z1051 29),Z4974,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1833,(R Z5708 u102 102),Z1833,Z1833⟩,⟨(R u113 Z2708 113),Z6550,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4162,Z7552,(R u15 Z314 15)⟩,⟨Z1321,Z5126,Z1321,Z1321⟩,⟨Z2083,(R Z6028 u64 64),Z2083,Z2083⟩,⟨Z3018,Z6704,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z519 15),Z4382,(R Z7758 u64 64),(R u15 Z519 15)⟩,⟨(R Z1439 u60 60),(R Z5375 u84 84),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R Z2265 u60 60),Z6194,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3325,(R Z6855 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z4556 u102 102),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1590 93),Z5521,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),Z6358,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3633,Z7243,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4058 u84 84),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u65 Z125 65)⟩,⟨Z1114,Z5005,Z1114,Z1114⟩,⟨(R Z1865 u108 108),(R Z5760 u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6584,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z4258 u84 84),(R Z7604 u64 64),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1349,(R Z5158 u102 102),Z1349,Z1349⟩,⟨Z2156,Z6066,Z2156,Z2156⟩,⟨Z3044,(R (R Z6779 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R Z560 u79 79),Z4432,(R Z7786 u64 64),(R Z560 u79 79)⟩,⟨(R u93 Z1484 93),Z5420,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3375,(R (R Z6941 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z908,(R Z4619 u102 102),Z908,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5553 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z6396,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3682,(R (R Z7305 u16 16) u80 80),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R (R Z7400 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z983 u84 84),Z4907,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1763 u102 102),Z5610,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2576 49),Z6442,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z182,Z4098,(R (R (R Z7482 u16 16) u64 64) u80 80),Z182⟩,⟨Z1192,(R Z5078 u84 84),Z1192,Z1192⟩,⟨Z1946,Z5966,Z1946,Z1946⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z6628 u64 64),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z477,(R Z4295 u84 84),Z7708,Z477⟩,⟨Z1384,(R Z5329 u84 84),Z1384,Z1384⟩,⟨Z2199,Z6118,Z2199,Z2199⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z6805 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z605,Z4486,(R Z7823 u108 108),Z605⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5453,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6290 u64 64),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3489,(R Z7138 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R (R Z7421 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u24 Z1001 24),(R Z4951 u84 84),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1821,Z5662,Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6526,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z267,Z4138,Z7518,Z267⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5102,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2030,(R Z6002 u108 108),Z2030,Z2030⟩,⟨(R u62 Z2964 62),Z6666,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z503,(R Z4336 u102 102),(R Z7741 u108 108),Z503⟩,⟨Z1413,(R Z5353 u84 84),Z1413,Z1413⟩,⟨(R Z2240 u108 108),Z6156,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3263,(R Z6838 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z696 u13 13),(R Z4520 u102 102),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1555 29),Z5488,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6328 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3582,(R (R Z7192 u16 16) u80 80),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R (R Z7448 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z4981,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z5716,Z1837,Z1837⟩,⟨Z2734,Z6558,Z2734,Z2734⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4167,(R Z7563 u64 64),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1328,Z5137,Z1328,Z1328⟩,⟨(R u109 Z2110 109),Z6036,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3028 124),(R Z6712 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u15 Z529 15),Z4402,(R Z7767 u64 64),(R u15 Z529 15)⟩,⟨Z1445,(R (R Z5383 u84 84) u102 102),Z1445,Z1445⟩,⟨(R u45 Z2299 45),Z6202,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3333,(R Z6864 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4569,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z5527,Z1606,Z1606⟩,⟨(R u113 Z2512 113),Z6366,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3641,(R Z7273 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R (R Z7466 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1140,Z5014,Z1140,Z1140⟩,⟨(R Z1870 u108 108),Z5774,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2796 56),Z6592,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z429 u13 13),(R Z4263 u84 84),(R Z7614 u108 108),(R Z429 u13 13)⟩,⟨Z1354,Z5173,Z1354,Z1354⟩,⟨Z2170,(R Z6076 u108 108),Z2170,Z2170⟩,⟨(R u124 Z3082 124),(R (R Z6784 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4446,(R Z7795 u64 64),(R Z564 u79 79)⟩,⟨(R u93 Z1488 93),Z5425,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z6242,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3422,(R (R Z7021 u64 64) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R Z930 u84 84),Z4654,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5567,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z6410,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3716,(R Z7313 u108 108),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36134 ok36134)
