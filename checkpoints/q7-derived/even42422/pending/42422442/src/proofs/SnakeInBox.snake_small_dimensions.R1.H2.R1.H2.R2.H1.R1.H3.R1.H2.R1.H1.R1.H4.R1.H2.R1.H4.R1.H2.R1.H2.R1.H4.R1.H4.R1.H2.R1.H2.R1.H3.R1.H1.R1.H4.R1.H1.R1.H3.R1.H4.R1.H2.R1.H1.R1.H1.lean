import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s40518 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3178821) (lf 8781397859094644441110) (lf 548869)) (node (lf 26940786663433) (lf 1117002671837872200) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502125705) (lf 918829989817319470) (lf 119310502125705) (lf 119310502125705)) (node (lf 109412288176133265261412394) (lf 1007664) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13490004101) (lf 3187075) (lf 891802890871013412) (lf 13490004101)) (node (lf 91277957943850287122169870) (lf 774704906136551452) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839151123) (lf 9371954895824997842998) (lf 5839151123) (lf 5839151123)) (node (lf 16577880275) (lf 1130534361642156102) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 900827139132686376) (lf 1044953867785797680) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 6641611585233067819048) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827037) (lf 85221278351368) (lf 1827037) (lf 1827037)) (node (lf 1693419988130267224) (lf 140746615554056) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 15101075613) (lf 918833285130903604) (lf 140753058463812) (lf 15101075613)) (node (lf 1581121) (lf 7084369473998944649260) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1071941932995690510) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 6124994650483552600078) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3408207) (lf 127553416003606) (lf 1597587)) (node (lf 1044928033423917192) (lf 1144026466477916236) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772246155) (lf 819754096549871668) (lf 15772246155) (lf 15772246155)) (node (lf 8389500973) (lf 135250333057072) (lf 8389500973) (lf 8389500973))) (node (node (lf 42334217805837) (lf 112163272884259) (lf 1098969576328527910) (lf 42334217805837)) (node (lf 35737416605737) (lf 8264952078723155656732) (lf 35737416605737) (lf 35737416605737)) (node (lf 134154915823764) (lf 963875881695756352) (lf 134154915823764) (lf 134154915823764)) (node (lf 136905641205941) (lf 1044953871208480856) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 810733704834072708) (lf 864785697394393132) (lf 15838576708) (lf 810733704834072708)) (node (lf 1548459) (lf 810740300225347624) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 1071941932593037320) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 7969885227341442498568) (lf 2089211) (lf 2089211))) (node (node (lf 88255274414891845003001860) (lf 864791194952532022) (lf 8560262142076933308496) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 900814491796176940) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 747682760361295894) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 130851414065166) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 1153035863883120662) (lf 11074117765)) (node (lf 26941055131685) (lf 123158389555296) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027697804) (lf 918833288352202804) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1040495) (lf 16846274670) (lf 1040495) (lf 1040495))) (node (node (lf 112711552835717) (lf 900809546141335580) (lf 8781587019075087368230) (lf 112711552835717)) (node (lf 64324987412501) (lf 9150449837458353291292) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415303) (lf 1117002667073142856) (lf 135804250415303) (lf 135804250415303)) (node (lf 113039213249465437307715638) (lf 1130534364192292972) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 117659959222418) (lf 1144008874291871788) (lf 134154915053656) (lf 117659959222418)) (node (lf 4362575917) (lf 9150485872852442087464) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 10403020812) (lf 1843297) (lf 1843297)) (node (lf 140204310388959) (lf 81373255860236) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1368103) (lf 900825483422728227) (lf 1153052362060709992) (lf 1368103)) (node (lf 963880284776317062) (lf 1144008871808827436) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040927463) (lf 747687708499165220) (lf 16040927463) (lf 16040927463)) (node (lf 3522857) (lf 1153052356020912142) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11208302727) (lf 3359083) (lf 891802890870849572) (lf 11208302727)) (node (lf 1062952877763674276) (lf 7379454319987958022172) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436448841) (lf 864791192335286326) (lf 5436448841) (lf 5436448841)) (node (lf 7449944145) (lf 130852286480452) (lf 7449944145) (lf 7449944145))) (node (node (lf 14026924169) (lf 85770228752412) (lf 108856349327408) (lf 14026924169)) (node (lf 1499191) (lf 9150593952646429409308) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 1117010363654537302) (lf 6510288969) (lf 6510288969)) (node (lf 135805189939383) (lf 82472499068936) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1279055281468375052) (lf 1008901980485607470) (lf 936857579513495620) (lf 1279055281468375052)) (node (lf 4362592311) (lf 6641611587432091074604) (lf 4362592311) (lf 4362592311)) (node (lf 17248821465) (lf 698140415144149006) (lf 17248821465) (lf 17248821465)) (node (lf 3187075) (lf 17181016076) (lf 3187075) (lf 3187075))) (node (node (lf 100616656707719) (lf 105564056027200) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874309) (lf 9371765740242601426990) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751456828358694338600) (lf 11141341222) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408183) (lf 130851816718356) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 936831191234248726) (lf 1138821)) (node (lf 57727649128485) (lf 1144024267454660680) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035209) (lf 963865986091106350) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 108862053597232) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3416479) (lf 8560181053094384680996) (lf 2885787659)) (node (lf 855780147877691534) (lf 7084333436405832597532) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728659) (lf 7896107289032050409536) (lf 1728659) (lf 1728659)) (node (lf 68727597867123) (lf 140754334302278) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 29139004465171) (lf 1008898686447255592) (lf 1062977062656868400) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 7527055300772736909352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 85221278515208) (lf 1810587) (lf 1810587)) (node (lf 141303956299993) (lf 118756383326216) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 319523) (lf 1008905279020367907) (lf 8707800060372300988486) (lf 319523)) (node (lf 1441187619047702576) (lf 819749698503360556) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 140754333843470) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 1153003977508569102) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3342675) (lf 135249997512726) (lf 1409359877)) (node (lf 3154485291) (lf 1008923977362178134) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 8265006135112823734324) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 2056260) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11610988683) (lf 774708756574732316) (lf 127554489745446) (lf 11610988683)) (node (lf 11215908654132681343016) (lf 7084369465202851627036) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 48934106587207) (lf 9371954901322555981888) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 1130538760896692312) (lf 2023543) (lf 2023543))) (node (node (lf 450583) (lf 918841537910636588) (lf 118760544075846) (lf 450583)) (node (lf 1564843) (lf 8264961092519480180776) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 1130538755527983112) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675347516) (lf 7969930263337716285448) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905692598437) (lf 963870381587324982) (lf 8707908152260916215888) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 9150503889449974857772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 16845553686) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 972855590743736334) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 9076770944255903072278) (lf 1006706695)) (node (lf 26941055082509) (lf 136350381604984) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747527) (lf 963869284625989684) (lf 7449747527) (lf 7449747527)) (node (lf 8523735087) (lf 2097307) (lf 8523735087) (lf 8523735087))) (node (node (lf 3154239499) (lf 918820090991370268) (lf 1153052357631524902) (lf 3154239499)) (node (lf 11363716799950764785684) (lf 8265042150715703230492) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9076798002144061571270) (lf 9150548943038434689100) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204444672231) (lf 1108016360619688046) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 5972877333) (lf 819750800632234030) (lf 130857453863016) (lf 5972877333)) (node (lf 4094074909) (lf 8265060171711282511912) (lf 4094074909) (lf 4094074909)) (node (lf 193520556802128) (lf 936833944040112140) (lf 193520556802128) (lf 193520556802128)) (node (lf 9445881521099197104318) (lf 90169349013516) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 30239321546759) (lf 918839882200670272) (lf 30239321546759) (lf 30239321546759)) (node (lf 1646665) (lf 7896017207143898185774) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 16845668388) (lf 16577847527) (lf 16577847527)) (node (lf 3457325) (lf 738671705970737172) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355835527) (lf 3408241) (lf 1071946878650023972) (lf 13355835527)) (node (lf 1062952877763625100) (lf 9150341751067296202780) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 663625) (lf 900819989354315830) (lf 663625) (lf 663625)) (node (lf 7315726385) (lf 135250333057092) (lf 7315726385) (lf 7315726385))) (node (node (lf 1712269) (lf 1144003926019784732) (lf 17180426288) (lf 1712269)) (node (lf 65424633159703) (lf 9372062967922403770396) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 9372063005305799114848) (lf 14564384969) (lf 14564384969)) (node (lf 9150697582724241866934) (lf 1153011673687425032) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312397) (lf 95668451377198) (lf 140750776483908) (lf 10537312397)) (node (lf 4228309039) (lf 8264925065921484406828) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 85221681004558) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 7674737324360576057356) (lf 3293443) (lf 3293443))) (node (node (lf 127005875364007) (lf 1144019866924638272) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 8265006131814288850990) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 891803996086911014) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391803) (lf 7969930269934786052116) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1071939182068629526) (lf 1138823)) (node (lf 10920940892388331929608) (lf 1008918477656555596) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1044949476249747592) (lf 9371954891426951331886) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8389501035) (lf 118757658394672) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624270987) (lf 3539325) (lf 8781695104366632828964) (lf 13624270987)) (node (lf 1071961176664227982) (lf 8264925057125391384604) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443449555) (lf 9371846814931498893376) (lf 16443449555) (lf 16443449555)) (node (lf 66528306044981) (lf 1130531063778312272) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 29139004465157) (lf 92369916493864) (lf 140753326932016) (lf 29139004465157)) (node (lf 1007677) (lf 9371729708147047514152) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 936833943771676680) (lf 1826971) (lf 1826971)) (node (lf 136905641238745) (lf 17180983304) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1368227) (lf 1116991674574110772) (lf 8560262136579375169606) (lf 1368227)) (node (lf 17248559293) (lf 7896071249239915102252) (lf 17248559293) (lf 17248559293)) (node (lf 7047258149) (lf 16845537300) (lf 7047258149) (lf 7047258149)) (node (lf 3522841) (lf 7674593210272011567118) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483134469) (lf 3473751) (lf 140747555242006) (lf 2483134469)) (node (lf 7181033515) (lf 117660831416406) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939109294114947140) (lf 7896107282434980642868) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 16846028880) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10537246853) (lf 810737553593761820) (lf 891803990382641190) (lf 10537246853)) (node (lf 12148170899) (lf 8264961085922410414108) (lf 12148170899) (lf 12148170899)) (node (lf 65426781003847) (lf 8265060189303468556360) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511223) (lf 1130533264412213352) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3691175955) (lf 1008900880973791267) (lf 17181491270) (lf 3691175955)) (node (lf 1466523) (lf 7896071247040891846696) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 1130481581190922252) (lf 15101304989) (lf 15101304989)) (node (lf 2089087) (lf 8560262102494514708488) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499013) (lf 1008906378532118582) (lf 1153051260938453072) (lf 99517413499013)) (node (lf 5839069255) (lf 9150548925446248644652) (lf 5839069255) (lf 5839069255)) (node (lf 7047274567) (lf 1044920335768289302) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 7969885230639977381902) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3539297) (lf 1153049058022850582) (lf 1543626759)) (node (lf 90673421238059478307651620) (lf 139648916504700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449698319) (lf 9371954894725486215220) (lf 7449698319) (lf 7449698319)) (node (lf 1144045712696983726) (lf 114359611818052) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 385039) (lf 963877533110681628) (lf 13959299120) (lf 385039)) (node (lf 134702859460757) (lf 8265060165114212745244) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061472918) (lf 1008918475039309900) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775440055) (lf 630578717843881992) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 153937533648916) (lf 900815593925050414) (lf 130857722298476) (lf 153937533648916)) (node (lf 8389107741) (lf 8265105207707556298792) (lf 8389107741) (lf 8389107741)) (node (lf 17248821471) (lf 1062934733606715404) (lf 17248821471) (lf 17248821471)) (node (lf 141304358772929) (lf 747674507178983436) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 56628003266567) (lf 963877535526600768) (lf 56628003266567) (lf 56628003266567)) (node (lf 40136939708425) (lf 9371756733043346669614) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 972867689868099620) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 1044916484390125588) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 108862657576996) (lf 7305658333200028598407)) (node (lf 61026184060971) (lf 6641602571436743295004) (lf 61026184060971) (lf 61026184060971)) (node (lf 6510223433) (lf 9150503894947532996662) (lf 6510223433) (lf 6510223433)) (node (lf 1657385143260479536) (lf 1130517868967493702) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1543675923) (lf 878296496611885096) (lf 1062958370958917680) (lf 1543675923)) (node (lf 11437512784544503480342) (lf 6715389554328785485864) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101272265) (lf 1130480481410842632) (lf 15101272265) (lf 15101272265)) (node (lf 66528440393833) (lf 7969741112153366380552) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8117414155484147122316) (lf 1144021519413788718) (lf 1071971067906097220) (lf 8117414155484147122316)) (node (lf 8523341871) (lf 7084360466799689891884) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 85221681168398) (lf 1990885) (lf 1990885)) (node (lf 3449251) (lf 7969930265536739541004) (lf 3449251) (lf 3449251))) (node (node (lf 8486322024707362447522) (lf 963880277192015939) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745161) (lf 7896107279136445759534) (lf 57730333745161) (lf 57730333745161)) (node (lf 1117020816129425608) (lf 1130531060959739942) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3350935) (lf 738672805482364950) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 10066886678) (lf 1204363)) (node (lf 128104447385737) (lf 1117004870861127756) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 7084369478396991160372) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 129752774836272) (lf 8389501029) (lf 8389501029))) (node (node (lf 42333143932939) (lf 3473791) (lf 9076897052742051069988) (lf 42333143932939)) (node (lf 3288719405) (lf 6715425576528734748700) (lf 3288719405) (lf 3288719405)) (node (lf 16443449493) (lf 918839885421969472) (lf 16443449493) (lf 16443449493)) (node (lf 16712114419) (lf 1130534362313244752) (lf 16712114419) (lf 16712114419))) (node (node (lf 99516339626117) (lf 878297596391964716) (lf 13288128580) (lf 99516339626117)) (node (lf 417835) (lf 7527082322370501181480) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 1044920334828765192) (lf 2056395) (lf 2056395)) (node (lf 1121531563521933528) (lf 1044909887320522760) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 29140078370853) (lf 107214464319540) (lf 8707908146763358076998) (lf 29140078370853)) (node (lf 581699) (lf 9371810775139363586092) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1044920335634071572) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 1062927584633159694) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 7969930271034297679894) (lf 9463472261)) (node (lf 15772000427) (lf 1117015860944044099) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 9371846808334429126708) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 16846225512) (lf 1957999) (lf 1957999))) (node (node (lf 13758603405) (lf 878301993364799516) (lf 7674737338654227218470) (lf 13758603405)) (node (lf 16308920467) (lf 7379562406379015110684) (lf 16308920467) (lf 16308920467)) (node (lf 12617969311018801217558) (lf 9371909869724328706120) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 69826975260727) (lf 1130538761970434152) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782145171) (lf 1116987276527599660) (lf 130855843250256) (lf 118209782145171)) (node (lf 2056347) (lf 9371810772940340330536) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 747682759690207244) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529086) (lf 1153049057083326472) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8412526040113757855906) (lf 100063880175670) (lf 1153051261475323992) (lf 8412526040113757855906)) (node (lf 127008023060679) (lf 1008900882853265452) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 1130538756467507222) (lf 7449927719) (lf 7449927719)) (node (lf 3227943) (lf 8560262105793049591822) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 91270471270436) (lf 4764917767)) (node (lf 130303739125925) (lf 6420223628153316507676) (lf 130303739125925) (lf 130303739125925)) (node (lf 1504262754050588686) (lf 7527136373262611120182) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 1144045712696983726) (lf 127553751547972) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9597722761) (lf 1008913529384468508) (lf 15972810800) (lf 9597722761)) (node (lf 1098981675319574676) (lf 8265105201110486532124) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526963769431) (lf 1144026463994871884) (lf 66526963769431) (lf 66526963769431)) (node (lf 135805995245751) (lf 7674485120582419595272) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1286299) (lf 918841538044854318) (lf 17181818990) (lf 1286299)) (node (lf 12685058221) (lf 1008898683830009896) (lf 12685058221) (lf 12685058221)) (node (lf 15101305041) (lf 1130537656284774412) (lf 15101305041) (lf 15101305041)) (node (lf 1157564758855778496) (lf 140746883989516) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 88859811120685952352403462) (lf 1008913531800387648) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 7896026214343152943150) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032805) (lf 1130533259848810532) (lf 8121032805) (lf 8121032805)) (node (lf 3375413) (lf 108861583835156) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205152082650513412) (lf 3408249) (lf 129753378816036) (lf 9740205152082650513412)) (node (lf 25841409253391) (lf 7527046286976412385308) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206729) (lf 963870384137617462) (lf 15101206729) (lf 15101206729)) (node (lf 7986913395) (lf 1130531063107223622) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013707411) (lf 810740302842593320) (lf 1044949469739221040) (lf 12013707411)) (node (lf 105015642742935) (lf 7895981175048344272936) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454570696) (lf 1130485978969063432) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872496543863466164312) (lf 891787497708060680) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 19193643022) (lf 878307492533633076) (lf 1062968266563715140) (lf 19193643022)) (node (lf 17114341567) (lf 8264952087519248678956) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 972862741193359374) (lf 1990887) (lf 1990887)) (node (lf 3383707) (lf 8707836057283482812428) (lf 3383707) (lf 3383707))) (node (node (lf 1384489) (lf 1008916274136809539) (lf 1384489) (lf 1384489)) (node (lf 119311039013063) (lf 9371846805035894243374) (lf 119311039013063) (lf 119311039013063)) (node (lf 1117020816129196200) (lf 1107976778201088038) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3473729) (lf 747680004737122326) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 1153012774138593302) (lf 90119)) (node (lf 57727649128487) (lf 109962102538312) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147913) (lf 9371864819434403758126) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 2056240) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490266249) (lf 3219847) (lf 972867685371641892) (lf 13490266249)) (node (lf 91277957943850287122137102) (lf 9371720694350722990108) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12470512451469747699730) (lf 1116992771468492854) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880243) (lf 1098987171132375110) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 918826688060915747) (lf 1062968266563715120) (lf 1220629)) (node (lf 1107989974220161174) (lf 6715398561528040243240) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810643) (lf 137997836484616) (lf 1810643) (lf 1810643)) (node (lf 141303956300021) (lf 9127362568) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1843393) (lf 918841538447507508) (lf 140753326932036) (lf 1843393)) (node (lf 1441187619047702576) (lf 7527091331768779194412) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925283) (lf 1130534357884059662) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 675618012652552206) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 129752439291926) (lf 7158066364012550996100)) (node (lf 127554691580040) (lf 1144026463994478659) (lf 127554691580040) (lf 127554691580040)) (node (lf 1053954476615417994) (lf 7379562419573154644020) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315497005) (lf 138005219033136) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887652997285959254020) (lf 117660831105059) (lf 140748628820006) (lf 9887652997285959254020)) (node (lf 3288703017) (lf 9150395794262824747036) (lf 3288703017) (lf 3288703017)) (node (lf 134155184259220) (lf 9371909865326282195008) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712114357) (lf 1130531064315183192) (lf 16712114357) (lf 16712114357))) (node (node (lf 1237015) (lf 900814488306286627) (lf 15972810820) (lf 1237015)) (node (lf 1548443) (lf 9371756729744811786280) (lf 1548443) (lf 1548443)) (node (lf 8389402717) (lf 1130534357481406472) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 8560181037701221892104) (lf 2056435) (lf 2056435))) (node (node (lf 88255274414894044026257412) (lf 864791188510081078) (lf 8707836094666878156880) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 9371846803936382615596) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 85222217875478) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 17181032462) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 8560262110191096102934) (lf 11074183301)) (node (lf 26941055131661) (lf 1144037461594194016) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 9371864822732938641460) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735087) (lf 16846323828) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552966797) (lf 900805692213452828) (lf 1153035864956862502) (lf 112711552966797)) (node (lf 64324987297813) (lf 864776898684125212) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 9372062992111659581512) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204444672243) (lf 1130537662727225452) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 963870385950048390) (lf 810743593928343587) (lf 135254426697816) (lf 963870385950048390)) (node (lf 4362575901) (lf 900812292772921384) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401323098192) (lf 16845471756) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445881521099734106334) (lf 82472767504396) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 30239724216359) (lf 900825483422752832) (lf 1153052362329145452) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 6715425586424339398702) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577798375) (lf 90170355744804) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 6051207677487115059220) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3457387) (lf 972867685371478052) (lf 13355786375)) (node (lf 1062944631225090188) (lf 7527028272577902870556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223437) (lf 9371810780636921724982) (lf 6510223437) (lf 6510223437)) (node (lf 7449944113) (lf 138004682096708) (lf 7449944113) (lf 7449944113))) (node (node (lf 1712271) (lf 89620667662364) (lf 114354578554928) (lf 1712271)) (node (lf 65424633258023) (lf 1008892086760243228) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120967257) (lf 9372062999808240975958) (lf 8120967257) (lf 8120967257)) (node (lf 9372063017957968363734) (lf 1153003977105915912) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1279072873654419468) (lf 1008913530592428078) (lf 972886377069330500) (lf 1279072873654419468)) (node (lf 4362592303) (lf 6715398563727063498796) (lf 4362592303) (lf 4362592303)) (node (lf 17248821457) (lf 738675560569667598) (lf 17248821457) (lf 17248821457)) (node (lf 3195139) (lf 936825693676273676) (lf 3195139) (lf 3195139))) (node (node (lf 127005875314855) (lf 105561438314560) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120437257) (lf 7379562416274619760686) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 16845684774) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424567) (lf 135249863294996) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 972859988790083606) (lf 1204357)) (node (lf 57727112224777) (lf 1144024269602144328) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 9371909855430677545006) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 138001997414448) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3441021) (lf 8707755005684329529380) (lf 5033271307)) (node (lf 1071961176664260774) (lf 7379481341585722294300) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309215443) (lf 8265042170506912530496) (lf 16309215443) (lf 16309215443)) (node (lf 66528306159669) (lf 972891879123910736) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1946329093) (lf 1008898681950724136) (lf 1071984262045827120) (lf 1946329093)) (node (lf 516157) (lf 7895990182247599030312) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 137997836648456) (lf 1827027) (lf 1827027)) (node (lf 136905775456473) (lf 127552476479496) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 352291) (lf 1008905283517022260) (lf 8781587036667273412678) (lf 352291)) (node (lf 175926223028272) (lf 9371765739143089799212) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 738675560972320788) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 738668407435853838) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 17181098006) (lf 2483101701)) (node (lf 3020251147) (lf 1117010368419266646) (lf 3020251147) (lf 3020251147)) (node (lf 44535388872717) (lf 9150449850652492824628) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 13288824902) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13758472331) (lf 878296495806578716) (lf 129753513033766) (lf 13758472331)) (node (lf 1466419) (lf 7379517370382741323804) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 1116998269026631744) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827109511283) (lf 140751985139800) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 712727) (lf 963864889196724268) (lf 127556637229126) (lf 712727)) (node (lf 1564827) (lf 819747499480105000) (lf 1564827) (lf 1564827)) (node (lf 8389369885) (lf 140747891343368) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675216444) (lf 8560226073697495678984) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99517145063557) (lf 963877534855512118) (lf 8781695128555888640080) (lf 99517145063557)) (node (lf 11953940559313576148996) (lf 918828890305691692) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 85222218039318) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 1044913185855406094) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 1153040261929697302) (lf 1543577607)) (node (lf 59926672416805) (lf 136347764326467) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436399631) (lf 9371909858729212428340) (lf 5436399631) (lf 5436399631)) (node (lf 140203773485231) (lf 2097403) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 122891) (lf 918841536836894748) (lf 9076897053841562697766) (lf 122891)) (node (lf 99517816152213) (lf 900805695703154716) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 963882478765523020) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204444672215) (lf 1130538762373087342) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 5972877321) (lf 864786796906020910) (lf 134155988795496) (lf 5972877321)) (node (lf 8389107765) (lf 9150503887250951602216) (lf 8389107765) (lf 8389107765)) (node (lf 193520556769360) (lf 972862741059141644) (lf 193520556769360) (lf 193520556769360)) (node (lf 9408965512754617893054) (lf 7305649320498383061004) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 56627600613383) (lf 918841539252813888) (lf 56627600613383) (lf 56627600613383)) (node (lf 44535120453701) (lf 8264952088618760306734) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 90170355908644) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 91269397528596) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 1098968476816900132) (lf 11208417415)) (node (lf 1433647) (lf 756690507627036700) (lf 1433647) (lf 1433647)) (node (lf 794705) (lf 9371846809433940754486) (lf 794705) (lf 794705)) (node (lf 7315529777) (lf 17181139012) (lf 7315529777) (lf 7315529777))) (node (node (lf 1712265) (lf 1144000075715338268) (lf 936857579513495600) (lf 1712265)) (node (lf 11437260579116744491030) (lf 1144000075715805212) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711885015) (lf 1144037459111149664) (lf 16711885015) (lf 16711885015)) (node (lf 9372063017957162926262) (lf 91268592222216) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12684861589) (lf 95665833664558) (lf 972891874627551300) (lf 12684861589)) (node (lf 516151) (lf 783720901484331052) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 137998239137806) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 7969885229540465754124) (lf 3326211) (lf 3326211))) (node (node (lf 127005338427527) (lf 1144021520621748288) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333810761) (lf 9150449847353957941294) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835899561) (lf 936839992360697894) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440955) (lf 1153035863748902932) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3408201) (lf 1098960780235505686) (lf 1204359)) (node (lf 92919941079177) (lf 1008918473160097859) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044953874296258696) (lf 1116988373421981742) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7315742797) (lf 138003205521456) (lf 7315742797) (lf 7315742797))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 1153049058962374692) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 9150368772665060474908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352149) (lf 7896125303430559924288) (lf 14564352149) (lf 14564352149)) (node (lf 68727329300533) (lf 1062963871671484496) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 99516339626131) (lf 107213659013160) (lf 1099009158747635760) (lf 99516339626131)) (node (lf 516147) (lf 6715425583125804515368) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 1130517864806744072) (lf 1728715) (lf 1728715)) (node (lf 141303956185305) (lf 891787497708224520) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1400995) (lf 98964368424995) (lf 8707836089169320017990) (lf 1400995)) (node (lf 140750441922748) (lf 8265006130714777223212) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 85222083821588) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 8781397854696597929998) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 7674737329858134196246) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 1144031961552699459) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947084) (lf 8265042163909842763828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307833036972) (lf 14496784472) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 11610988677) (lf 810733699330375708) (lf 936839987327434790) (lf 11610988677)) (node (lf 16308936883) (lf 9150404801462079504412) (lf 16308936883) (lf 16308936883)) (node (lf 65426781003799) (lf 8265105225299742343240) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440279127) (lf 1071984265065775208) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 5838659603) (lf 1008900885470511148) (lf 118761215164496) (lf 5838659603)) (node (lf 2056371) (lf 8265006128515753967656) (lf 2056371) (lf 2056371)) (node (lf 1810637) (lf 698140415009931276) (lf 1810637) (lf 1810637)) (node (lf 1720444884832141422) (lf 8707836055084459556872) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 125906229502117) (lf 1008913531129298998) (lf 1153052360450097232) (lf 125906229502117)) (node (lf 6912925767) (lf 963864886579478572) (lf 6912925767) (lf 6912925767)) (node (lf 7047274535) (lf 1071941933532561430) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 7969930266636251168782) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 1153051257046138902) (lf 2617368583)) (node (lf 90673421184014633310388236) (lf 139646433460291) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7449665551) (lf 1116991671956865076) (lf 7449665551) (lf 7449665551)) (node (lf 131407344877742) (lf 138002668585028) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11745222795) (lf 1008892084880695324) (lf 14496235568) (lf 11745222795)) (node (lf 134702322458773) (lf 9150503880653881835548) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 9371954907919625748556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775308983) (lf 630578719186059272) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1261056275651919880) (lf 900815587818102830) (lf 134156257230956) (lf 1261056275651919880)) (node (lf 12953559221) (lf 9150548923247225389096) (lf 12953559221) (lf 12953559221)) (node (lf 123709890961617) (lf 1130533258238197772) (lf 123709890961617) (lf 123709890961617)) (node (lf 141303956119745) (lf 891789696731316236) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 88858040197222780681601030) (lf 1008911876090232867) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852103) (lf 7084369475098456277038) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 1044925283906158628) (lf 15503777959) (lf 15503777959)) (node (lf 3522863) (lf 1062930883168043028) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1122313) (lf 3277175) (lf 114360215797796) (lf 1122313)) (node (lf 26941189316623) (lf 6715389547731715719196) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085556937) (lf 918834387863830582) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657385143260282928) (lf 972886381565771846) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 5570207763) (lf 783718697226534947) (lf 1107994367903711280) (lf 5570207763)) (node (lf 100617327796375) (lf 7084324435803647606824) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 698136016694919176) (lf 16711950553) (lf 16711950553)) (node (lf 66528440393817) (lf 9002758780282980319240) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 157234323701774) (lf 819754091852234787) (lf 1107999865461932100) (lf 157234323701774)) (node (lf 1040447) (lf 7379508371979579588652) (lf 1040447) (lf 1040447)) (node (lf 1876163) (lf 891797947900542990) (lf 1876163) (lf 1876163)) (node (lf 3482023) (lf 8560226075896518934540) (lf 3482023) (lf 3482023))) (node (node (lf 8486285992611741450374) (lf 963880284506996808) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99135754527527676485877828) (lf 8265042160611307880494) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1117020816129425576) (lf 1062940781927301158) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375425) (lf 90170020102166) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335435) (lf 3457357) (lf 108861718052886) (lf 1335435)) (node (lf 92919873962120) (lf 112161125793868) (lf 92919873962120) (lf 92919873962120)) (node (lf 630859) (lf 7527091336166825705524) (lf 630859) (lf 630859)) (node (lf 7315693645) (lf 138004547862576) (lf 7315693645) (lf 7315693645))) (node (node (lf 42334217674763) (lf 3506559) (lf 11140464678) (lf 42334217674763)) (node (lf 35737416622121) (lf 7084360458003596869660) (lf 35737416622121) (lf 35737416622121)) (node (lf 134155184308434) (lf 9371864829330008408128) (lf 134155184308434) (lf 134155184308434)) (node (lf 136905641320629) (lf 1107999867945271376) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10537312389) (lf 810742501865848876) (lf 13959299140) (lf 10537312389)) (node (lf 11585104751533025017898) (lf 7896017203845363302440) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1663131) (lf 1130531058946473992) (lf 1663131) (lf 1663131)) (node (lf 1024123) (lf 1062924286098440200) (lf 1024123) (lf 1024123))) (node (node (lf 88253503491431971867082756) (lf 1144013272338382900) (lf 1153049061244076102) (lf 88253503491431971867082756)) (node (lf 614467) (lf 7527172396562072010796) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1071941933398343700) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 140747018207246) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 8707800033984021921814) (lf 10000343173)) (node (lf 11745452171) (lf 1117015865977405536) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 7896125296833490157620) (lf 130306155323533) (lf 130306155323533)) (node (lf 909419) (lf 15838961772) (lf 909419) (lf 909419))) (node (node (lf 13758734477) (lf 864780749122306076) (lf 7969885243834116915238) (lf 13758734477)) (node (lf 8929043885775664726162) (lf 7527136358968959959068) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104419557713788950) (lf 9150593976835685220424) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 69826975031351) (lf 140753058881640) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782145159) (lf 94568939749420) (lf 17181573200) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 7527172394363048755240) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 1130494775330652172) (lf 17114603743) (lf 17114603743)) (node (lf 141304358953199) (lf 1153051256106614792) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8412490009117514285188) (lf 107214598537270) (lf 1153056759033544792) (lf 8412490009117514285188)) (node (lf 118210990497927) (lf 9371954890327439704108) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 140747891458070) (lf 7986798663) (lf 7986798663)) (node (lf 3309863) (lf 8781623034677966864398) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 7969741127546529169444) (lf 4765048839)) (node (lf 130304812884133) (lf 6641584557038233780252) (lf 130304812884133) (lf 130304812884133)) (node (lf 1504262754050555918) (lf 7896071254737473241142) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7449976937) (lf 138004279394372) (lf 7449976937) (lf 7449976937))) (node (node (lf 1171597) (lf 1116982328255512604) (lf 16375513136) (lf 1171597)) (node (lf 1098977826827436180) (lf 9150548916650155622428) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288983) (lf 9150593984532266614870) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323415) (lf 1152999579059339272) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1269907) (lf 963865983540813870) (lf 135256305746036) (lf 1269907)) (node (lf 12685058205) (lf 9371954888128416448552) (lf 12685058205) (lf 12685058205)) (node (lf 17248821469) (lf 1107970729880502284) (lf 17248821469) (lf 17248821469)) (node (lf 141304291655872) (lf 114358605185036) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 100617059377319) (lf 1116998271643877440) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964745) (lf 8264961095818015064110) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032777) (lf 1071946881670430756) (lf 8121032777) (lf 8121032777)) (node (lf 3391797) (lf 114359142055956) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11342520455) (lf 3424633) (lf 134151425392676) (lf 11342520455)) (node (lf 61026049777679) (lf 7895981168451274506268) (lf 61026049777679) (lf 61026049777679)) (node (lf 123159329734856) (lf 9371909859828724056118) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852679251) (lf 1062958374113345606) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 819747494782369827) (lf 1062963868517138480) (lf 14161191059)) (node (lf 135802505322663) (lf 8264916056523206393896) (lf 135802505322663) (lf 135802505322663)) (node (lf 761939) (lf 738675560167014408) (lf 761939) (lf 761939)) (node (lf 1693419988264583272) (lf 936823494652854280) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 157234323701774) (lf 900818892459933748) (lf 1071975465952673860) (lf 157234323701774)) (node (lf 12819292335) (lf 9150395803058917769260) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 1044920335231418382) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 1153040261258608652) (lf 3178761) (lf 3178761))) (node (node (lf 26940786663461) (lf 1008916280780783688) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 7896125293534955274286) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020815994978472) (lf 140748629696550) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3506497) (lf 91269531746326) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 10066722838) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 109959484866627) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668971721) (lf 8265105211006091182126) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726091) (lf 10402431024) (lf 15906726091) (lf 15906726091))) (node (node (lf 900812293645844612) (lf 3375485) (lf 1044925280483311652) (lf 900812293645844612)) (node (lf 131403384971431) (lf 6641611578635998052380) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761491) (lf 1144014369366966326) (lf 1761491) (lf 1761491)) (node (lf 9224480056519836713138) (lf 1107994370387132486) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946329107) (lf 918841537642201128) (lf 1108004263508508720) (lf 1946329107)) (node (lf 1107986125593821334) (lf 7084333443002902364200) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810635) (lf 10402988040) (lf 1810635) (lf 1810635)) (node (lf 136905775554793) (lf 108860778528776) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15033958556) (lf 963869287243235380) (lf 7969930297422576746566) (lf 15033958556)) (node (lf 1441187619047702576) (lf 7896026213243641315372) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990851) (lf 1107970730014720014) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 7674521152677973508110) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3539279) (lf 130851950936086) (lf 1089541)) (node (lf 127554691563656) (lf 1144026468625399884) (lf 127554691563656) (lf 127554691563656)) (node (lf 1679437) (lf 7527136372163099492404) (lf 1679437) (lf 1679437)) (node (lf 68726792429645) (lf 17181925424) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9887797121270128132100) (lf 756694358065217564) (lf 108862791794726) (lf 9887797121270128132100)) (node (lf 4362477613) (lf 810733703155580956) (lf 4362477613) (lf 4362477613)) (node (lf 134155184308372) (lf 9150593972437638709312) (lf 134155184308372) (lf 134155184308372)) (node (lf 16443547829) (lf 1071975468972752984) (lf 16443547829) (lf 16443547829))) (node (node (lf 188435) (lf 900827139401121836) (lf 2097220) (lf 188435)) (node (lf 2056381) (lf 7379517376979811090472) (lf 2056381) (lf 2056381)) (node (lf 6510321693) (lf 1130537656016338952) (lf 6510321693) (lf 6510321693)) (node (lf 2056427) (lf 8707754990291166740488) (lf 2056427) (lf 2056427))) (node (node (lf 99517413531813) (lf 878307492667850806) (lf 9076770976141740277840) (lf 99517413531813)) (node (lf 11953940561512800755778) (lf 7896125292435443646508) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443613413) (lf 10403102742) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 891790796243107854) (lf 3473695) (lf 3473695)))) (node (node (node (lf 738671712145571973) (lf 3375457) (lf 8707836062781040951318) (lf 738671712145571973)) (node (lf 59926403964965) (lf 1144037459110920259) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472097464460) (lf 8265105214304626065460) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 909359) (lf 16510050422) (lf 909359) (lf 909359))) (node (node (lf 7527046286980775231620) (lf 900827138327379996) (lf 8560262118987189125158) (lf 7527046286980775231620)) (node (lf 11363464594523139899412) (lf 9371810766343270563868) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804250415255) (lf 1144024264971616328) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775538391) (lf 140754334613612) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 117659959222406) (lf 810743601377476654) (lf 17181638744) (lf 117659959222406)) (node (lf 8389140541) (lf 9371846801737359360040) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401323098192) (lf 85221546950668) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445881521099734106302) (lf 7305586270103599759372) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 25841275035655) (lf 900827140743299136) (lf 9076897093423981297774) (lf 25841275035655)) (node (lf 8486466154191170060422) (lf 7084360467899201519662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 137999715532836) (lf 15638257863) (lf 15638257863)) (node (lf 3375405) (lf 82473304375316) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 1044925280483147812) (lf 10134610055)) (node (lf 1062952877763674252) (lf 7895963154052764991516) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 663629) (lf 7896107283534492270646) (lf 663629) (lf 663629)) (node (lf 7449747505) (lf 134150821412932) (lf 7449747505) (lf 7449747505))) (node (node (lf 1155209) (lf 85770229014556) (lf 118753161936944) (lf 1155209)) (node (lf 65424633258007) (lf 9371954881531346681884) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901705) (lf 1144031961553010774) (lf 8120901705) (lf 8120901705)) (node (lf 9372063017957968363702) (lf 90169080578056) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1279072875734867988) (lf 1116988376039227438) (lf 1044943972181000260) (lf 1279072875734867988)) (node (lf 532543) (lf 7084333445201925619756) (lf 532543) (lf 532543)) (node (lf 9445746397716005191888) (lf 747682759824424974) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3219847) (lf 972854491232108556) (lf 3219847) (lf 3219847))) (node (node (lf 127004935774343) (lf 107215269625920) (lf 127004935774343) (lf 127004935774343)) (node (lf 57730333745221) (lf 7527136368864564609070) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835915945) (lf 91269867536422) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506487) (lf 17181081620) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1044917583901753366) (lf 1335429)) (node (lf 57727649128457) (lf 963882476215304259) (lf 57727649128457) (lf 57727649128457)) (node (lf 1044953874766045382) (lf 9150593962542034059310) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9224444023324234301610) (lf 114359611818032) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3473789) (lf 8560262117887677497380) (lf 9597722763)) (node (lf 1071952929991475342) (lf 7527055294175667142684) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 9150485886046581620800) (lf 14430134419) (lf 14430134419)) (node (lf 68727329415221) (lf 1130522267685158992) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3557007381) (lf 1008913530189774888) (lf 140753058463792) (lf 3557007381)) (node (lf 499763) (lf 8264925063722461151272) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 891797947497889800) (lf 1827019) (lf 1827019)) (node (lf 141303956283625) (lf 129751499767816) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 417827) (lf 1008905279020490804) (lf 9076734941847163109446) (lf 417827)) (node (lf 175926223011888) (lf 7379562415175108132908) (lf 175926223011888) (lf 175926223011888)) (node (lf 7852597349) (lf 85222083657748) (lf 7852597349) (lf 7852597349)) (node (lf 3408153) (lf 90169483231246) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 891795194289618966) (lf 4630585349)) (node (lf 7181017131) (lf 117658683932758) (lf 7181017131) (lf 7181017131)) (node (lf 59928820162573) (lf 864790092823658548) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833233612) (lf 16845946950) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 95118293049483) (lf 783715955829489692) (lf 135251071254566) (lf 95118293049483)) (node (lf 3691421747) (lf 7527091322972686172188) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 9372062987713613070400) (lf 48934106488855) (lf 48934106488855)) (node (lf 69827109511271) (lf 140754334449752) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 5838659591) (lf 963864884029186092) (lf 129755660517446) (lf 5838659591)) (node (lf 2056383) (lf 7379562412976084877352) (lf 2056383) (lf 2056383)) (node (lf 1843421) (lf 140754333794312) (lf 1843421) (lf 1843421)) (node (lf 14020088513050138345532) (lf 8781587002582412951560) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125906229469349) (lf 1008906378532012067) (lf 1153049061915164752) (lf 125906229469349)) (node (lf 11953940561512599404548) (lf 9371864818334892130348) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449944167) (lf 891797948437413910) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 140747018371086) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 8707908120375079010326) (lf 2617319431)) (node (lf 59926672416781) (lf 136352529088632) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449747471) (lf 9150593965840568942644) (lf 7449747471) (lf 7449747471)) (node (lf 140203773452463) (lf 108862053597252) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3154239495) (lf 963859940924637212) (lf 557104) (lf 3154239495)) (node (lf 134702322573461) (lf 9371846795140289593372) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571222) (lf 9371909871923351961676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204444672183) (lf 140754334629998) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5972860937) (lf 878307492130979886) (lf 135255500439656) (lf 5972860937)) (node (lf 4094009373) (lf 918826691282436136) (lf 4094009373) (lf 4094009373)) (node (lf 15101321433) (lf 1044920335097200652) (lf 15101321433) (lf 15101321433)) (node (lf 141304358969569) (lf 7969732107153134878732) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 30239724199943) (lf 963875884313002048) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166964805) (lf 9150395804158429397038) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 891802896575283236) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 9932505108) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 140748494602276) (lf 13355901063)) (node (lf 26941189349415) (lf 9371702679952213475356) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436448841) (lf 7896125297933001785398) (lf 5436448841) (lf 5436448841)) (node (lf 7047094321) (lf 17181925444) (lf 7047094321) (lf 7047094321))) (node (node (lf 114358739894408) (lf 1144021518205829148) (lf 972886377069330480) (lf 114358739894408)) (node (lf 11437512784544503578646) (lf 6420241649148895789096) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622509769) (lf 1144050653250683000) (lf 123709622509769) (lf 123709622509769)) (node (lf 9372058511608756486326) (lf 747672309497905160) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14832345237) (lf 107214061666350) (lf 1044949469739221060) (lf 14832345237)) (node (lf 8523341879) (lf 9371729710346070769708) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 10403037198) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 8707754992490189996044) (lf 3350935) (lf 3350935))) (node (node (lf 127005875298439) (lf 918844280247222339) (lf 127005875298439) (lf 127005875298439)) (node (lf 48933703852041) (lf 864786794288775214) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108474212521) (lf 972868789379727398) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506491) (lf 1153049057888632852) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1107967979624464406) (lf 1335431)) (node (lf 128104447402149) (lf 1008918479804039244) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769480) (lf 9372062977818008420398) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792478797) (lf 127553751547952) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1155085) (lf 3383707) (lf 1153051257985663012) (lf 1155085)) (node (lf 26941189365801) (lf 783712105391308828) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443482329) (lf 8265060184905422045248) (lf 16443482329) (lf 16443482329)) (node (lf 13724918087124272316468) (lf 1130533262801600592) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10537312403) (lf 1144006675268616232) (lf 140753461166128) (lf 10537312403)) (node (lf 516139) (lf 7084360464600666636328) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 972862740790706184) (lf 2056403) (lf 2056403)) (node (lf 1153058410315284712) (lf 936823494653018120) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1466531) (lf 98966986260532) (lf 8781623065464292442182) (lf 1466531)) (node (lf 1597507) (lf 9150449846254446313516) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 891797948303196180) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 1153012773601722382) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3539287) (lf 7969885235038023893014) (lf 4630683653)) (node (lf 11745468587) (lf 1144031966183538774) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323595) (lf 9150485879449511854132) (lf 130306155323595) (lf 130306155323595)) (node (lf 1067481769849749676) (lf 16846094424) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13758472325) (lf 819744752848519196) (lf 972868784883269670) (lf 13758472325)) (node (lf 12282388627) (lf 819740902410338332) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 9150548940839411433544) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440148023) (lf 1130534363923857512) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5838659591) (lf 1008900880973979692) (lf 127557308317776) (lf 5838659591)) (node (lf 1400987) (lf 9150449844055423057960) (lf 1400987) (lf 1400987)) (node (lf 1810589) (lf 738675560435449868) (lf 1810589) (lf 1810589)) (node (lf 1720444884832141374) (lf 1153040260990173192) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 125906229436549) (lf 1116992774085738550) (lf 8781695132953935151192) (lf 125906229436549)) (node (lf 5839052807) (lf 9371909854331165917228) (lf 5839052807) (lf 5839052807)) (node (lf 7986864231) (lf 1130534358420930582) (lf 7986864231) (lf 7986864231)) (node (lf 3162407) (lf 8781587005880947834894) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3260771) (lf 1153052356557783062) (lf 4764852231)) (node (lf 90673421238057828838834188) (lf 139651063988348) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1504262754050588742) (lf 1144013269855338548) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 139654017663150) (lf 118757658394692) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 11745222791) (lf 1008895937198424092) (lf 15570108464) (lf 11745222791)) (node (lf 846776247694688404) (lf 918820094212669468) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777753) (lf 1117004866096398412) (lf 1777753) (lf 1777753)) (node (lf 140204310421719) (lf 7674476113383164837896) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 153937533648904) (lf 900827139535339566) (lf 135255768875116) (lf 153937533648904)) (node (lf 12953559213) (lf 963862687556223016) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474265) (lf 1071941932861472780) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304291852512) (lf 936825693676109836) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 88859811084653856798556166) (lf 1008911880586788928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 7379517380278345973806) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 1130531060825522212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211569) (lf 140747420860436) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2751537159) (lf 3309943) (lf 118758262374436) (lf 2751537159)) (node (lf 61026184060967) (lf 7084324429206577840156) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027432137) (lf 9371864823832450269238) (lf 14027432137) (lf 14027432137)) (node (lf 1657385142991847472) (lf 1130522267014070342) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 5570224147) (lf 783718705078321192) (lf 140750776483888) (lf 5570224147)) (node (lf 135801968418983) (lf 7379472340983537303592) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885001) (lf 1130481580922486792) (lf 16711885001) (lf 16711885001)) (node (lf 66528440295513) (lf 9127198728) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 19193315342) (lf 819754099167117364) (lf 140751447654468) (lf 19193315342)) (node (lf 12953575607) (lf 7527082324569524437036) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 936833944174329870) (lf 1876131) (lf 1876131)) (node (lf 3514795) (lf 8707800028486463782924) (lf 3514795) (lf 3514795))) (node (node (lf 8486322021408760414342) (lf 1008916274136809507) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877768) (lf 9150485876150976970798) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1049465172316979368) (lf 1071947981182058534) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3408193) (lf 8707601875600417259542) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597579) (lf 3490125) (lf 114359276273686) (lf 1597579)) (node (lf 127554691580068) (lf 112158508154947) (lf 127554691580068) (lf 127554691580068)) (node (lf 15772262603) (lf 7896026217641687826484) (lf 15772262603) (lf 15772262603)) (node (lf 7315693613) (lf 130852286480432) (lf 7315693613) (lf 7315693613))) (node (node (lf 24740957888517) (lf 3539327) (lf 936839987327270950) (lf 24740957888517)) (node (lf 3288719401) (lf 7527082315773431414812) (lf 3288719401) (lf 3288719401)) (node (lf 120960776290452) (lf 8265105220901695832128) (lf 120960776290452) (lf 120960776290452)) (node (lf 16443662517) (lf 140751448268880) (lf 16443662517) (lf 16443662517))) (node (node (lf 12147990677) (lf 878300894926897196) (lf 14496235588) (lf 12147990677)) (node (lf 1564861) (lf 8264952085320225423400) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 1062934733338279944) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040507) (lf 140746615717896) (lf 1040507) (lf 1040507))) (node (node (lf 88255274414894044227608610) (lf 1144013269854871604) (lf 1153051260267364422) (lf 88255274414894044227608610)) (node (lf 680003) (lf 7896107278036934131756) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 1130534358286712852) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 108861181181966) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 8781587010278994346006) (lf 11074084997)) (node (lf 15772016811) (lf 123156242071648) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472298815690) (lf 8265060178308352278580) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 909415) (lf 16846258284) (lf 909415) (lf 909415))) (node (node (lf 95118293049477) (lf 864776894858919964) (lf 7969930279830390702118) (lf 95118293049477)) (node (lf 1482805) (lf 7896071240443822080028) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713690646) (lf 1008916276016054344) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 113039213253971786519593014) (lf 140754334580840) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 100065692762246) (lf 94566322036780) (lf 127557845188696) (lf 100065692762246)) (node (lf 1548349) (lf 7896107275837910876200) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 85221546786828) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953183) (lf 1153052355618258952) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8412526037914533249156) (lf 1144014371850010678) (lf 8781713156148537688168) (lf 8412526037914533249156)) (node (lf 127008023044231) (lf 1116987273910353964) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798631) (lf 140747555692566) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 1153040261392826382) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9002758795676143108132) (lf 9597689991)) (node (lf 130303739076749) (lf 6715371533333206204444) (lf 130303739076749) (lf 130303739076749)) (node (lf 1504262753647902734) (lf 8265006136212335362102) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7449976913) (lf 129752774836292) (lf 7449976913) (lf 7449976913))) (node (node (lf 14026924173) (lf 1116978477548462108) (lf 16509747248) (lf 14026924173)) (node (lf 9002857884217955877012) (lf 963856090486456348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401673) (lf 1008923972597448790) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323383) (lf 6124985639985762959368) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1269899) (lf 963877534318641198) (lf 17181868148) (lf 1269899)) (node (lf 12684992669) (lf 1116985074887098408) (lf 12684992669) (lf 12684992669)) (node (lf 141302345441489) (lf 140754333827084) (lf 141302345441489) (lf 141302345441489)) (node (lf 141303889002688) (lf 127552744914956) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 96218610196615) (lf 1116998268757762112) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 9150404811357684154414) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032745) (lf 91269867372582) (lf 8121032745) (lf 8121032745)) (node (lf 3424565) (lf 118757188632596) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13490004103) (lf 3449251) (lf 135250937036836) (lf 13490004103)) (node (lf 91277957943850287122169894) (lf 8264916049926136627228) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 9150593966940080570422) (lf 1728595) (lf 1728595)) (node (lf 7986896979) (lf 1130533262130511942) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013723795) (lf 819747502097350696) (lf 1071971067906097200) (lf 12013723795)) (node (lf 135801968320663) (lf 774711503206318120) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 747682759421771784) (lf 761931) (lf 761931)) (node (lf 1693419988264583256) (lf 1044909887320358920) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1581213) (lf 900827139937992756) (lf 140751984590916) (lf 1581213)) (node (lf 17114325175) (lf 810742499248603180) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 1130531059349127182) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 1153051256375050252) (lf 3211529) (lf 3211529))) (node (node (lf 22542605918217) (lf 1117002666804314147) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 8265060175009817395246) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 140754334040102) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 7674593214670058078230) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 1106053) (lf 3293509) (lf 891795194289455126) (lf 1106053)) (node (lf 26940786647049) (lf 109964250021960) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311039013001) (lf 9150548926545760272430) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726059) (lf 16844881968) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 3391869) (lf 7969885242734605287460) (lf 1006739467)) (node (lf 131403384938639) (lf 6715398554930970476572) (lf 131403384938639) (lf 131403384938639)) (node (lf 1990867) (lf 7527172407557188288576) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 140750777180230) (lf 2007157) (lf 2007157))) (node (node (lf 3556941843) (lf 1008898681950502947) (lf 140751984590896) (lf 3556941843)) (node (lf 1107989974220062870) (lf 7379481348182792060968) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056413) (lf 16845438984) (lf 2056413) (lf 2056413)) (node (lf 141303956300009) (lf 114358336749576) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 303139) (lf 963869282075697204) (lf 8560226107782356140102) (lf 303139)) (node (lf 175926223028284) (lf 8264961094718503436332) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990819) (lf 140747891392526) (lf 1990819) (lf 1990819)) (node (lf 3195149) (lf 8781325797102559870990) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3277139) (lf 134150485868566) (lf 872488965)) (node (lf 1400875) (lf 1008923970718318659) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 7896071253637961613364) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 1269828) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10537246859) (lf 878294296783290396) (lf 114360350015526) (lf 10537246859)) (node (lf 4362477609) (lf 9371756723147742019612) (lf 4362477609) (lf 4362477609)) (node (lf 1761367) (lf 1008911877969543232) (lf 1761367) (lf 1761367)) (node (lf 1117027414004498612) (lf 1130534362850115672) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 188423) (lf 918828892922937388) (lf 114362497499206) (lf 188423)) (node (lf 1564851) (lf 7527091329569755938856) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 1107970729612066824) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 1153030365385375752) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 95119098552453) (lf 900819991971561526) (lf 1153040265822011472) (lf 95119098552453)) (node (lf 11953832472922519257092) (lf 8265060173910305767468) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676901) (lf 10067337238) (lf 15906676901) (lf 15906676901)) (node (lf 3490079) (lf 936826793187901454) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3408225) (lf 8781623039076013375510) (lf 1105927)) (node (lf 33538393350181) (lf 1144037463741677664) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062970472298815628) (lf 9150548929844295155764) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 8523735147) (lf 16846340214) (lf 8523735147) (lf 8523735147))) (node (node (lf 1171471) (lf 918823944650850332) (lf 1153051258119880742) (lf 1171471)) (node (lf 11363716799950764785700) (lf 7896107269240841109532) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804116066455) (lf 8265105227498765598796) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775538359) (lf 1130537662861443182) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1543675913) (lf 878300895061114926) (lf 129757942218856) (lf 1543675913)) (node (lf 4094074925) (lf 7896125290236420390952) (lf 4094074925) (lf 4094074925)) (node (lf 193520556802136) (lf 891797947766325260) (lf 193520556802136) (lf 193520556802136)) (node (lf 9445881521099733975230) (lf 738667307924226060) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 56628003282983) (lf 918839888039215168) (lf 56628003282983) (lf 56628003282983)) (node (lf 1035945575395639430) (lf 7527082325669036064814) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 11007123492) (lf 15638257831) (lf 15638257831)) (node (lf 3391789) (lf 7969669061156398088212) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208351879) (lf 3375473) (lf 1062939679261065252) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 8264898035527627112476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 8265042165009354391606) (lf 6510223433) (lf 6510223433)) (node (lf 7315726417) (lf 138005084799044) (lf 7315726417) (lf 7315726417))) (node (node (lf 14026907785) (lf 107212853706780) (lf 127550328700976) (lf 14026907785)) (node (lf 65425170161703) (lf 1116978477817331740) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101272279) (lf 1117015861212676192) (lf 15101272279) (lf 15101272279)) (node (lf 9372063017957968232630) (lf 9002749773083725561864) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1279072875734867980) (lf 95665833492515) (lf 1062958370958917700) (lf 1279072875734867980)) (node (lf 8523358271) (lf 7527055302971760164908) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 1130494775464869902) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 140746884153356) (lf 3260675) (lf 3260675))) (node (node (lf 100617059360903) (lf 1144019869408149568) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 7896071250339426730030) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108608430249) (lf 137999849914406) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359035) (lf 936830091722784788) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1062931982679670806) (lf 1597573)) (node (lf 10920940888539839889416) (lf 963882483530252364) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 972891882211819656) (lf 1008901982364893230) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1941613) (lf 138002668585008) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3506557) (lf 8707836070477622345764) (lf 13624254603)) (node (lf 1071961176664260750) (lf 7895990175650529263644) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309182611) (lf 900825486912454720) (lf 16309182611) (lf 16309182611)) (node (lf 68727597867061) (lf 1044949473161969744) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3556941829) (lf 1116985077504344104) (lf 1071986461069115440) (lf 3556941829)) (node (lf 499755) (lf 783718702461075496) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 1130512367248523272) (lf 2056415) (lf 2056415)) (node (lf 141303956283609) (lf 130851011411976) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1351843) (lf 1008913530995081268) (lf 1153035867104346182) (lf 1351843)) (node (lf 17248559295) (lf 7527136367765052981292) (lf 17248559295) (lf 17248559295)) (node (lf 7047258181) (lf 10403086356) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 8560027918612425900046) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 936831191234412566) (lf 1409392645)) (node (lf 3154468875) (lf 117656066375747) (lf 3154468875) (lf 3154468875)) (node (lf 59928551661581) (lf 9371810779537410097204) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233580) (lf 13959913552) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 112711552835723) (lf 878297595318222876) (lf 17181229094) (lf 112711552835723)) (node (lf 12282405043) (lf 7896026204447548293148) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254295) (lf 1144019866925105216) (lf 65426915254295) (lf 65426915254295)) (node (lf 69827109511255) (lf 1062977065811017832) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5838921751) (lf 963877534184423468) (lf 135253218738246) (lf 5838921751)) (node (lf 1466539) (lf 7527136365566029725736) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 698136016963354636) (lf 15101305037) (lf 15101305037)) (node (lf 114852565098911132447113276) (lf 1153035862943596552) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125905424130181) (lf 1008906383028650038) (lf 8781713142954398154832) (lf 125905424130181)) (node (lf 1630279) (lf 8265105209906579554348) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 936833944711200790) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 7674737325460087685134) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 8781695096670051434518) (lf 4764803079)) (node (lf 59926403915789) (lf 1144050655733727352) (lf 59926403915789) (lf 59926403915789)) (node (lf 5033746447) (lf 1008905280899776564) (lf 5033746447) (lf 5033746447)) (node (lf 139654017663206) (lf 138001997414468) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 122887) (lf 963856087936163868) (lf 13288128560) (lf 122887)) (node (lf 103915996881045) (lf 7896125283639350624284) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076770979996205891734) (lf 9150593979034708475980) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775440087) (lf 140754334695542) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 153933104447496) (lf 900815587817930787) (lf 17181769832) (lf 153933104447496)) (node (lf 8389107757) (lf 9371864816135868874792) (lf 8389107757) (lf 8389107757)) (node (lf 15101321425) (lf 1130531059214909452) (lf 15101321425) (lf 15101321425)) (node (lf 141304358969537) (lf 1153011673955860492) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 56628540203047) (lf 963875879145463872) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 810743598760230958) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 1130512369127571492) (lf 16577781959) (lf 16577781959)) (node (lf 3457327) (lf 891794094777827348) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 11006410788) (lf 13356032135)) (node (lf 26941189349391) (lf 6420241642551826022428) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510223437) (lf 8265060179407863906358) (lf 6510223437) (lf 6510223437)) (node (lf 1657385143260479568) (lf 936857584546742342) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1204243) (lf 774711505823563816) (lf 1044943972181000240) (lf 1204243)) (node (lf 11437512780695877238806) (lf 6641602578033813061672) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930391) (lf 698134917183275016) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 7674593206973476683784) (lf 2039929) (lf 2039929))) (node (node (lf 14832345229) (lf 1144009973803499566) (lf 1062963868517138500) (lf 14832345229)) (node (lf 516143) (lf 6715425585324827770924) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 16845488142) (lf 1925349) (lf 1925349)) (node (lf 3416479) (lf 1153030365653811212) (lf 3416479) (lf 3416479))) (node (node (lf 6715398561535624495238) (lf 918844288233209928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874249) (lf 9371810776238875213870) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 1044926383417786406) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522875) (lf 6125057705276382412822) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 140747555078166) (lf 1597575)) (node (lf 128104447402121) (lf 1117004865827602499) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044953874766045320) (lf 1144009971320455214) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 68726792478765) (lf 138004279394352) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 24740957888523) (lf 3408255) (lf 1153052357497307172) (lf 24740957888523)) (node (lf 35737416622125) (lf 9371729701549977747484) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832836757) (lf 9150503900445091135552) (lf 14832836757) (lf 14832836757)) (node (lf 13724936101522781798452) (lf 1071971070926241872) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12147925139) (lf 783720904101576748) (lf 1108019656671526960) (lf 12147925139)) (node (lf 1007679) (lf 7379508369780556333096) (lf 1007679) (lf 1007679)) (node (lf 1728667) (lf 1130522262853320712) (lf 1728667) (lf 1728667)) (node (lf 1153058410315284696) (lf 972852292208853000) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1351717) (lf 98964368547892) (lf 1153040265150922822) (lf 1351717)) (node (lf 565315) (lf 864785694777147436) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 936833944576983060) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 936826793187737614) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 1153030366324899862) (lf 4630814725)) (node (lf 11611234443) (lf 1117015863829921888) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 900818889842688052) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307430383788) (lf 15570526312) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 11611119757) (lf 819740898585133084) (lf 1044926379994939430) (lf 11611119757)) (node (lf 16308953267) (lf 9371765730346996776988) (lf 16308953267) (lf 16308953267)) (node (lf 12618104419557713788998) (lf 963880279742267464) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 69826975260759) (lf 1108013062084804712) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5838921751) (lf 1008913530458210348) (lf 129756331606096) (lf 5838921751)) (node (lf 2056363) (lf 864783495753891880) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 1130493675819008012) (lf 14832738461) (lf 14832738461)) (node (lf 1720444884832075838) (lf 8707908112678497615880) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 6641602578041397330052) (lf 100066497888310) (lf 1153049062452035672) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 9150593961442522431532) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 1107970730551590934) (lf 7449927751) (lf 7449927751)) (node (lf 3211559) (lf 1153035863346249742) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617434119) (lf 3309923) (lf 747687701318516772) (lf 2617434119)) (node (lf 90673421238059478307602444) (lf 6346436651858344083484) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1504246260973486094) (lf 7379562420672666271798) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 139654017630382) (lf 138003205521476) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 95667109314694) (lf 1008892084880957468) (lf 15838576688) (lf 95667109314694)) (node (lf 1098981675319574692) (lf 9371864809538799108124) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332287348809) (lf 9372062994310682837068) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310421687) (lf 639585918440816648) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 153937533632520) (lf 918829992434565166) (lf 17181802604) (lf 153937533632520)) (node (lf 12953559197) (lf 9150593959243499175976) (lf 12953559197) (lf 12953559197)) (node (lf 15101305049) (lf 1130534357749841932) (lf 15101305049) (lf 15101305049)) (node (lf 141304291852480) (lf 972854491231944716) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 88859811120682653817520134) (lf 1008911876090257472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 7527091332868290822190) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 1062939682415673380) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 9932668948) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4899282953) (lf 3375481) (lf 127554355527716) (lf 4899282953)) (node (lf 61026184060943) (lf 7379472334386467536924) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206733) (lf 8265105215404137693238) (lf 15101206733) (lf 15101206733)) (node (lf 1657384043480219696) (lf 1044943975603830854) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10134659219) (lf 878297596123529256) (lf 972891874627551280) (lf 10134659219)) (node (lf 135801968418967) (lf 7527046293573482151976) (lf 135801968418967) (lf 135801968418967)) (node (lf 136904298930377) (lf 698140414741495816) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528306077785) (lf 74771354484744) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 19193643030) (lf 864790095440904244) (lf 1044953867785797700) (lf 19193643030)) (node (lf 12953575599) (lf 7896017206044386557996) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1130517865209397262) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 1153035863212032012) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707295297670) (lf 1008916278633300040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135754527527676485861384) (lf 900815591307804718) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9150634525732254580904) (lf 1130534359494672422) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440961) (lf 1153011674626949142) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335443) (lf 3359055) (lf 118757322850326) (lf 1335443)) (node (lf 1044928033423917192) (lf 112163273277516) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13758980235) (lf 8264961099116549947444) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 138004682096688) (lf 8389501005) (lf 8389501005))) (node (node (lf 42333143932933) (lf 109964249595939) (lf 972868784883105830) (lf 42333143932933)) (node (lf 4362477615) (lf 7896017197248293535772) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269854691476) (lf 9150548936441364922432) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16712114405) (lf 140754334384208) (lf 16712114405) (lf 16712114405))) (node (node (lf 12147925125) (lf 819749701120606252) (lf 15570108484) (lf 12147925125)) (node (lf 1548467) (lf 9150395800859894513704) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 1130533257969762312) (lf 1810525) (lf 1810525)) (node (lf 1007723) (lf 7674737322161552801800) (lf 1007723) (lf 1007723))) (node (node (lf 88255274378863047984037892) (lf 1144021519816441908) (lf 1153052359779008582) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 8265042159511796252716) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 738675561106538518) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 114358739402766) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 9076734915458884042774) (lf 10000375941)) (node (lf 1417261) (lf 123153624596547) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 9150503893848021368884) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7449927727) (lf 15973179502) (lf 7449927727) (lf 7449927727))) (node (node (lf 112710479093893) (lf 878307490923020316) (lf 8560226090190170095654) (lf 112710479093893)) (node (lf 64324987412517) (lf 8265006121918684200988) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104419007622332438) (lf 9371954905720602493000) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 113038991888536552793096246) (lf 1071986464089030764) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 117657878806662) (lf 107213927448620) (lf 129756868477016) (lf 117657878806662)) (node (lf 4362575925) (lf 8265042157312772997160) (lf 4362575925) (lf 4362575925)) (node (lf 139653010940118) (lf 137998104920076) (lf 139653010940118) (lf 139653010940118)) (node (lf 141304358887647) (lf 666609713886167052) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8412526040113556504708) (lf 1144014369366499382) (lf 1153051262549065832) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 9372062976718496792620) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6912794663) (lf 140754333909014) (lf 6912794663) (lf 6912794663)) (node (lf 3457321) (lf 1153049057485979662) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 11006246948) (lf 10134560903)) (node (lf 846771849111306380) (lf 7084306414808068325404) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712209) (lf 9150449851752004452406) (lf 1712209) (lf 1712209)) (node (lf 7449976881) (lf 138004547862596) (lf 7449976881) (lf 7449976881))) (node (node (lf 1171593) (lf 1116999920441557020) (lf 2097200) (lf 1171593)) (node (lf 1098981675319459988) (lf 9371909845535072895004) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120901719) (lf 9371954913417183887446) (lf 8120901719) (lf 8120901719)) (node (lf 140204310192311) (lf 81372987424776) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1286173) (lf 1008901984982138926) (lf 17181884534) (lf 1286173)) (node (lf 1564735) (lf 1144006672785571880) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 698139315632504846) (lf 15101272273) (lf 15101272273)) (node (lf 3162371) (lf 129751768203276) (lf 3162371) (lf 3162371))) (node (node (lf 127005338443943) (lf 105561438289955) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933703852101) (lf 819750798014988334) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047028777) (lf 137999849750566) (lf 7047028777) (lf 7047028777)) (node (lf 3359031) (lf 129752305074196) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11342520453) (lf 3539321) (lf 17181212708) (lf 11342520453)) (node (lf 91277957880799342247591950) (lf 9150359765465805717532) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7718232147) (lf 1008906380411404342) (lf 7718232147) (lf 7718232147)) (node (lf 16577896691) (lf 1071965573368102982) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 864783498371137576) (lf 140751447654448) (lf 14161207443)) (node (lf 855784546461073558) (lf 9371720700947792756776) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558312547454173258) (lf 1130494775062216712) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 1693419988264484952) (lf 1098953083654111240) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1843357) (lf 918833290969448500) (lf 1071984262045827140) (lf 1843357)) (node (lf 17114325167) (lf 9371756731943835041836) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 1062934733740933134) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 81373390077966) (lf 3227913) (lf 3227913))) (node (node (lf 57727112241189) (lf 1117002666804314179) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906183) (lf 9150503890549486485550) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 1269808) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 8707610882799672016918) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p40518 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cce999880e85f7171c2f942f585ea0bec19d41f5832207d29a5c6030c614d263018652a68f0e5c01683aaa68b1cec32a53438f2a1e82438c23d0675200e4388802a68300b4996533f8b8a0e7c1ff83c283af06242df81d6a67b1704329533b84e6075299cc26b01ad4cde1cc85bb09560eda99ad24b10194cce42187baa663143421e52fd8b921cec99892fc875300b41d453318afe1962997c27503a94cb61cb8599075513460b58636899f133c28584d0a65701bc93a5329890a133202bc2e900ad4c9e2dd84b5076d4c964218780860f017c0424305860a0c9c183532380a2021c00240578312015a990c00b000e04f298fc007027d015e2d9805703ad0efe1cf83bea63b01a41e142df8356047c16dc2df063e0b6a98dc71d06e61cd498cd1dd02ed49260379248a62f13041df5315a62630b41a78b70a6270d1419f834116f90516283850106fa1d1a0a0c14500260502988c6cd25494c3e0c78041036d4ade1b292b68c6f03dc09046338c6e15bc319530d88e614bc223530b911a1f2643687c8a61316c42f053078cfe1a9a982c37b05fd4c0e07b813e833f061c018824f033d1bae33f92fc8dcf1b9c2bc86eaa60343ec87e865b21f14b7e18d92df110907de2e881f6a5ff0ddc93247ef913a0c6c3ff87ee8fc721f43f152fd8b921cec37252fb8dca1b8c17e84caa5f3121c34252f7832608dc01152f5802a16228add15b0dee450a979c39900b60eda978c2af06754bbe379913ca5db0c8c19a825ea5d706442e68588a5d31ed43bd52e780f21eb63d6887191061df23ebc8710fad4b961f783d51a1d4b8e11a82888d03162439186810a394b862e085f2a5bf22543f341a3830e48fc0d1488786c60e123b7c8870ede4b764238546a5b70d8c1c3487b86860e1a3b8c77110f54b661a28728a5af148c39352d5872e0ea2405c88110154b4e284851b087d4b460c3819e8e531c6c39452cf8512194a966c71b06961ca2965c5c10be14b261cb858f07c20ea2963c7890f5d4b162c783e50bc14ade95b8546a58714cc21f52c18e4214f436f8746a57f0dac0948176a57b0dbc0688178a5370d8c94d52bb869e189c39652b98a924ade1c492b5909a213c3fd51eb8a4e187c8f552b389761d9692087a28ec700143b28762a563182421143c780da0f1a957c5490e6e4ab68ed88448f1f21f43c743c7873e131c2e783c6a5570dfc3a552a98b4608542fa52a78b22067a921c39f24854a961be8744a54716842f952a1856e0cea94fc6a30e314a761578300a5370d141c45299803204fa3a5c7210e950f061cf83c0a52f121428e5295846a097a949cd831b021472403c843100d4a4644187ac8783130c1fc83c0a51f0fec946c5c52511490e26183f907891ece07c833a8edb1db43d9409382ba024a3cfd2430f3d4a2e1cf83c0a5130e7c1e152878b964a162e9828aa50706449415275873e49d2941c1f50b8e174c2095269a4d21e7a940c639051d49fe22b927d8ee61e923bcc7790f3d1c9e38d8726a3e3006409e4823a3e2208a93dc6030c9d49e69278884a4ef1c840fb85cd0ba21d2a93ac5d3078549ce2e881f4a4e306440fb526f81fa04f2936c0f7027949ae23e849c903f207c934c8951089499e08d81150045499611a828ea4c714cc24e5261873e0f1a92fd2450a9149761cf85d3078d496e0c885d303ed49662978473087d495e3a6874f194d495624284a2a4a720143c4c8710f1148ee2c7923aa4a31d3c66a524f912a207a926c52f087d492e4418802a493174c0fa482b912a20aa923c795108d1dce3b988228f8f22243e347798ef221142a45245a3ce211a921c895110920ce4278832a4831dc4417523f900e210c3d8523d86aa486a91dc5950ced1d163908744a4731a3c1a5872aa46f180c317523590ce19ca919c7dd10fa222a918c5c90c9d48be11a828aa45b170c2f845fb846a18ac0d482608bf317e42b685faa45715e42bf864ea45315b42b7864ea44f1dd44475225812a224e307921a90cf224c44a8866a447047c252486b8ee621aa904c34d241148868ed8884a43f1c743208732a42b0d2490a521d8326065419d479b8e3a0d9c320879b070d486e11a8264a39f1c748e7479b8f361cda8e7c641239d486620f851ca42f177433a51f58e3647d290ac71b0a561a3c39551f786c247da909d1fb070d1f0e3fa879591121e523b0d1fb070908ce3b087c3046548460d2920f86b2097a3edc8890fb548361d083a30a3947a68f48676a417040c343849ea41314ac310872ca40f0abc9015205868a0d0c5655203846a0d6419d52018a5605928ffc10302a147f638d868f070a1ca48fdd1e70fe947e63bc882b097547de15682eca3eb14ac39551f38f561ed644087b48caf1e6c1c546558caa15dc32b47fd870a1dde3bb87fc8fa71ddc3e948538ec2214c2b551f190da22623e7c86d0f9d1f2e44a87caa3df03dc01151ed890a127a8f5c6730e5a47a643491e79112221a8f0c71d23c147963f991e3912a1e7a8f0c64106e61cdc8efc17923bb226c3d3c84f0f4d476e44a8892a3b3025413251d7863e0c028eac89311321de43b9888510461cb427e8458a3a70d6c16b51d186b209828e7c3670e6e0e243cdc893112a1fca3bac7750f350e36235854887170e34185838aa39b14941a18164a3970d940bb51c9883a10f28e3c3610715) (ReplayFast.packedGroup 6 0x1c342f9542f8a761d1aa16c06927091e063c087baa85700b41d551eb80ce47aa0e9c08703a604c60988762a6c315e49b05429808206eaa13c7bb07921e029e8c59d27a1509602080eca84708540de5421808616a416981bca83f20b425b541d8b224fcaa0dc58f28094c9e993877ca833023c9585417804e50560248078a82710cc40d8836a7b308549ec483b8b7220eaa08c5a10e1a17c2a07c06d25195036212940b8b3a4b529fdc5c527f550062dc80272801502620e860ca80f0abc1815405a6fe20243c18078a80701a4946540184f64ffe03c93fda5d207529fdc3fb26394fe62e981f2a7ef1d7c9fac78501494fce018824925a14fc6205803d04320c1a9f7c5a903794fb6157837b06054fae2b69288a7d300f404253e786b2486a9f2c0bb08814f8e0308084a7c3086401e806127b14f7e2e085f4a7bb168c0dd53db8b3a4b4491f937ea7b3171c2d193d783ea07cc0de920703754f561948264a6bf018c9af53d3807a06da9e8c03726fd111e2d9820503a911062208505088d48e639d9238a3d70a1c8f54493892e124a9e7c37507254f362a393cb8fda211a9e4c2af05a94f1e2e881f2a4a708f42c44f8d8aee18b27c5cf8d20e6112c7c550918d46126a834c1250ec541962ca808700660934052925325a93e2e8398f8b20e2100c03190650cda4242832c06320ca19849db9068a78b15040c253c3a4524b829e0c5c1277f167c2f953bd86fa0cea9ddd22b0dd94ee602f9302a76f172c93053b590521e4a9d9c52d09394ec6297843ca123113493085cb21214ebe92583aaa54f045c08051d580664a9a7c5cf8d20e6112c7c5888920e13e2e83991d51f154e6609783b6a3ab4e64839844b23a94eb60958b3ca75709cc0ea53a98e2617e29b1c5c30e0a4d8a9d3d07720b2080c82f53a58ace4b529d1d335076d4e86299939f893a4e76289843ea7370a948e7539980c64a2a444c06311114e5e20f80929b9f37346e7851ca72b0cbc18453879fe60ba483e53798ed21eea1d3d24b074d4d3602f813ea113167c2fa5085967e11bc59d5081a10a42241f090809f1f3e3422590709f173e3c3368f8aa6772174993d24b26fd4bee8f18176a5df014c13985b303a94b2699981d6a3af475c1c952bb8e2613e2953c42b259142161ea83cb210949de0538022a47348ac9be5223a3ce2132904c5c124f547ae2e681f2a3ab41843369088912b0b840a043c58ba60f12444c5c50789220e38d91d49103174497d487d8e3647aa439c19124ed21b6024937890cb013499d486380b64d32430c399264d216637892ee90af061c95348558e364aea427c53324451cbe38d872e833b061c0ce419b830e066a0d0c18703410e961cb83a4874f0e5c1d343ad872e0eb20ecc18903b1074e0c481d2876f0e641db41d58312075239cc71d0e711cd638e87348e671c74399484d8e364822421c71b24711cae38d872a8e5b1c6c39647378e3a1cda3ffc3e5270d1f063ff87c08f531ffc3d4479d8ffe1e723c8c7ff0f21209e4278826903b213c42647f1909e20723b5c7f10ed51e0e3f887828ed3210c3b4480f9086203a41fc86d107d206e436881a902b21b440a47bf90da1efa3eec87d0fb91fb644487ec8ecf22243b3481991122062300c8950c0120a644a88288fbf22543ef47eb90ca1faa420c86510e51e1e44187868ebf22043af460190c2180241fc8630c0115ae42c856a907b215c2b5483990aa15aa27fc84109fd20de41e84fe905320dc27f4827907e13fa3f6c83909fd120e41484828fd7209c241431b8fda0c6a3f4c7eb06351d9e3f4831a800b1d9c002475f8ebe00123b4c76900091dae3b58004a72715fc31753918b960efa0ebc05b03ad4c761cf931ca5f31c8c97c419f8b2e067a958c3a125610f0603683c0a48701b492152a98b8e4aa2080c15b02011a1639186848e871c843a147478e421d1a3a4c7210e9107ce0c881f283e306440f844238742108a0b8c15902e106fe0c781be837b063c0de41b9831e06e20ddc18f037507be0c881ee8c1b1c9430643c5873e0f1215dc195057506de0c781b6a3eb0d448fa527380d649ca9b5c5cf26d54b061be92c0a4b701bc92d538f865e0ca4180538d804615ec0f944d1890a1322134c2d109a1098e131832104d14e2e2e79288a713018c9445387806a0eaa9c2c5cb2511481e1bd92068f7b1fc43de537d8b924df29c1c53d255549ce0c882fd24e54c5e2e7931687570e5c2c783aaa7031f0c1c1537f872e0eaa9bec73b0dc507de035819105fa07da9bdc16902414cbe296856490770624997482f89fe20bc43e883a87530e5c2c783a8a6f316cc99d537780d249829bac6030e76193a9b9c6050a394dc642f878190861e0403c525d80de49729b7c6030c594db63de856b0fe22162249c4930a390f0e1cf83c2a6d70e7c03684c707890f0e1e483c2a6d3085c0425367807602123f3c8950fce0c6a9b2c5eb0b112046078802f10214cee0c4820126754d8e33f86e2a6c315fc329535d873e4d729afc39f0b8a4d7620183c2a493064492444a58da60c12250c4a10a0612929adc35504bd4c8e36984ce902316fc02d8189073209cc991876b0ed21fc442188110f760edc09b81d8a6b315bc32953578a2614342645355865e0a229a9c32105114d46244851ca69f15ec2be8022a69b0e64174932703ae)) (q (ReplayFast.packedGroup 6 0x249cab0828f0516064401195592a7a05644558d511bae397404f842b2a923a4c75780e111e2081c68e5561aa7a056c0ae89192ac2554c75f8dd704ea00c46f98191004615ecaa481f31d5e07e447855539232057406b815b02ba557c0c895530045558648c815d1aaa09dc06b8d2eaa7b5584a9e8d50aac7146c2848444aac309241268dd6aabf557c13b82731be9557e28d85110a12145c6b28275252555760ae80d69c330c8c19a82650a36142470c955d1a7939ee191833504ca146c2848e7b1c3234f4aa3955d888a370c1278927085e3812aa3cd3d1c320c8c19a82650a36056c284815d031e554401184451c0a07e41cf842f0b2a00cc704955d13de4b5404188091a021e0caa3555d879e0f4470a82191a01556e6f282731ae155460ad815d2ab5550e0fd90729cf739ec191833504ca550c0ad815d2aa2092c1268d35031e008c2b981bb03f255743358d48aabb09341cf8d471a8a34e4aae805b0b7e0384677802d07a24ffaaaec5810af60cd419592cea7ff057406b826b27fd556e0dd818f0ae6008aaa8c323066a0994aa18e7b0a12146c2229551124e55660719554aaaf0d941c3492782b60574493892900455556aaa842d08523512aaacd49085e3942aa8c33502b60cac0ae82891232554c0119551124d554e494955181a235c42178d2eaa9f553c0fd820719f9553e6e0820119f55536aa6820904063702aa6cdd303f637baaa5c3350656194c07182889cf70c8c19a82652a86056c0ae954b00463974191833504ca37cc0c78dd703f6354412488ef0afa146c2849447088a1eac49387b508563a4caa68e7b25124a3c041821eaa9b05742df805b2a99552e191833504ca550c6f98d5102ba0e7c72e8e7b006616fc02d954b1bae09242ce81fb25a2553c3d5554b9be60e7c73d805b0b7e3974019857302ba06ec0fc954b1d5e086468e83d100f21decaa7c7b52a9b4eac0ea93391afd552e0fc8df3073e39ec72e8033079e163caa2954b100e4dfaaa5c7bb25de19b46bf80e11d2555162eb8222aa87056c0ae81910046551471d48f19cba16741248033073e39ec47882171a3a0f44aa15549873e39ec72e83cf0412215c49288f10f62020c9928d1d2a8f013c03c55458a12146c22295410a12146c222824b1252187c49f5543809e50faaa0c5731a820934494842f1b9606ec10a953f8cd2396248cc15b02ba246448b8022aa7b092c69a553b825605d2a9cc0a102cd54de1d1839f099554d623185210142059ca319520aa67169424d55318a46484c396552f8fc61fda304c7250c121472a96c19303220a22a95c52528fd54a638e85250fd9549e24284e90939549611d828eaa470e8421e55218a425342a8fd46f255a151aa8ec417081e1714930551ba48e1522a8cd2690a9502fe05f8170aa2f144c28684ccaa2b05e412bd2690a8d094e12b830f04a5544e8b68f2b07a2461aa81c71b2a0554468ed94c2aa1f0a64a86c643221d542e190831d2a130774a50550786fe0a46365853d0e8d0a36148832905192156290948510a954160ed8304aa0752ec396550186f6076ca7fd38f0515533e31082a5299d53f62d181bea9f714ec3a694f986fe1d22a6cc68f069e1884394888b111a1f743e494d8a9ef0ddc14554f58ba207c2246c523108504062468100850308a40688280a9e7190ca78c3730e6d53be15682eaa9db1774151910ca9d7177438048838c82220ca4f54e98b4e06eaa34c28128d21162a46c1032919539e293872ca9cb1c7435882ad0fde1cd2a71c68328794a060639280a9c31f9c3e28250a9bf1f4414054dd80d607baa6dc5a7037148ce36687468fc31d9c3f082ea8fa31e9c3e842c7a4660b1aa6cc2a30332094418c82c6a9af076c14554d5855a0b1aa69c52710a9090618c8241058d534620d8432a99f0d9c91a54cd83ce4c12a65c769107953261b38734a98f20cc25d54bf816652faa62c23506fe0a3aa61c373293d53060d282d4a97f02a401154bd834a086aa5dc827111d52e63b0872aa96f048c18254b5870a52ce8fd872ca46b190491a54b1893e52be2898442a95b187c20d872d0fe31fc421854ab883610c2a54c7e30f45529e2e681f0a94b476c39b54a383ce528606a8288a93f190439b549d8d5e1cd2a4dc0d102f5526612f94978b4e06f2a4ad1e90e4d524e1a8852b0c1e1cb2a48c1a505ad523e24284caa91b1a1c16c548b88361162a44c10305b5521e0338022a90b223c40e8542a46b48d439b5483a4fa11629ddc5c927754c2e310884d26160942a40c4d90a95208e4118454a8ff04340b2547d8e6e208c22c547b865e0982a3cc485093551de1948260a8eb4884395547386ee0a3a248c4910a3951c635d8734a8df0db4358873484ab0afc12a43f587620fd2a36d22927bd51ae2e381f0a8d31f4c41254678df61dc44455465a8ae053aa31c81b0f3120ce419889a8fe31fc444754618b5206e2a2fc88b28bb1dc4380545b88461472a2cc88d103610caa2bc7950f19515612f9453847218b2a28c043036d513e09186a9060551360ed8288a897168c0dc544980da4a2aa23c59d27e551162d19443807a06ea444c403111150c62d09430a3df01948f754418b7e0752a1fd2e727e550f607c82baa877019409f4895912a075aa1cc12f03ad50de01592e7283950d614380d6a867013403c54318b82) (q (ReplayFast.packedGroup 6 0x1e46b9877b0f6a21b26a5c58f0c06009c3298d4b0efa492c96a8dab884a18b26a5c027282e01e46b9804d050e37a2693c5af19f6217c2eb8e731d064e1267ece55013e393242fc0030c0633bc6ff85af19ee33ec67980270b4e08342d8804f00f21df43bd877f264a1e1c40587d710be4b142538cfd1caa349c2c68e651cd605742ae870f0c5e18b43ae823f084a0e0483282a9267235c2693c5b102b617843778e6b247239a4430813f1b5533f66778dff0b5e33dc679820d004e349a679cdff1a9635146798d55005a027c67e8d4699f733dc6ff8cef0b5e198c67d8d4b1a6a3554015809f1a8e351467ec04f041a506a67dcdff0cc633dc677820d0b5e009c67d8cfd009e50dc03c877d249637461d58dca99f737fc106851b0a22142428b8cfb013e376ca1b804901c64a4a67dccfb1ba133de6ff8cf70cda3522693c04f283533de28d850919ee10fc00185a726de37fc33686631d2d33de6ff8cef041a16bc6938cfd285650743318cfb0f624c943368cf71d2d50ae6ff866d20e54dd6a1680ec9a4f009c106815d0b62013ca1b90730892112c6ed8d6327fe035c1438dc099fb08342eb851b0a22142428b8dcf286e198c02680491cfe37a46b9822523d533ee10694370cc601340248ea51bda3a4c6bc44c39b26130c0a38daa99ef009ca0b8079009a012c2618da11d263582677ccef1a4233ce3318dfe99df000c6958d090b5e34546778dff2856180c0ae809f1a1a16c49ba8d2719f633f406b8cf300aa33da67eccf700b6015467e828719e533de0ad8861076e33dcab8c4a7027d33ee019858f101a492c94892d52866109467d956f8b4e18b29bac5c926e950d63a3864ea8670824a0e542b8cda34422d7c5af1c4d3a0e0c7815b0a12145c0ae95691b77008c021849c8b5f37fc682820d000637fc2d786f50dee1bbc26a802d286a50ac400880b0cc655c4a198dbb1d06137c9624e83aade3a0a764cec90b9a17246fc4ec99d9217446fa4dbb9b76172c2e78ec8aae337fc00185af286a198c37a86ef09aa142428b85ab0b6216cc24d8dbb2adf144428b8e7f1d0a3a1c6f4873b0cfe2202a1ac02d0b1e4c9a962c04f076d16be682820d0b1e50ac925885d0cc64b142d785ab1c8936ee0ae8dbb1bf23b246ad9435282e36126ddc3c71b764dd40a58db29b77052c6dd4e459c7e39149ba8e48aadb180c975556b81d61032ab4c39f082516be2d786f50bc1559e1f48e048987056c261813eaacb163c7025563a6fe3812ab0c1b104bd556621f862caaab167c31655538b3e18ba9a7c15b02ba4d3aaa4cd6908a63872aa3c4531ad15506386849aaa7f135424e4eaf9c12112470643a780f20e9c3be4df38b3e10142f84d958b52128a001c0031bfd23c647887b08347068c96a4003800638ea04fc3f92709000e04f8d950006145c2848dd780761272001c0031a82375c2178d089baf000c6f98323066a09946a08d951bae4e146868d15049a3abc6845065810e0292757c51b0a120f342228b9a9baf0f240018d411d5e038c6798e5d1a113656191833504ca027c6f980031b2a375c757c66b1a21375e0018323066a099404f8df31b2a350412680251bae165421780e319e6021c0528789100a0eb26ebc323066a099404f8df3000634246cacd410a3614242228d9501d600ec6c9824d2aaa34726cac5090a36111401d824d085e34746ca866b1b2d365621785090a3611142039385173636541e78d990b82110c8324d1d82b229e401d803d06460cc416a8d1c8887168438885f0800735046f9809f004a000c2218dd7009e3abc3348d7b2aba0a1c6f782010b7e4ffc75fc3d11cb13abe3348e5907a239726ebcdd70cd239da6ebc5cb25120f2475780e31bad3abe72e953e9baf19a46bd44438886000c0398df3013e00940ae80ed0cd63a3c737820d285a0f2406b82871bd601342d993fe9aa30f241f7942d1ced110e28d85090886000c126807306460cd413283af1bae35441eb84111735375e2168d518cd23a3a001cdf3013e00946eb8597040e3abc001804f287e0f441eb8e50800701cc0128003079203b4a168d508007081c2cb93f30f5e1e24126943f000655540524eaf9bae081c2cb93f30f624c946f9809f004a05749478eaf287e505c027804d1ae650d46f44eaf879235441e883db1caa142428d84451cd6157423d4d51840e165c9f987b1100e00946a88e4c9cf739cc1f38e4c9baf093404f8323066a099428d85091cf6375c75780430356111475f815914f22dd4a9ec10d1b1d4196284851709453afe2178e269d5f01cc10d4dd79cf60c8c19a82650a361424222824d1bc2389c1008dd69d270574a1a4e7b9cf608546e34e7b9be647ac6e392a9079235b47138e5d885e419270cc0df051d37ce32f8e3e9baf10bc57b4d51885e0eb268ec10d16e924662e381f291e3201c1d6409f86460cd4132815b02ba39ec04f818f2aa2551c01188f11232093432f8d549233142428d8445066a05641958d511d7e24641458df304ea256405088ae923308543318eae91e30c8c19a8265013e142428d84452a8e39ec195892711e2354475f8e5d08563a4c68e89191aff038c1474d1d84ee038c6bf48f186460cd413285090a3605740ad809f088a063c0119547032e39ec19595410516554a04fce7b06460cd4132815b0656057470c95632a7a) (ReplayFast.packedGroup 6 0x19b46a65285813e1dfc19a832b042e171c93ace1903e535266a4824920e54756aa08d449b831b4c181477fa50a1dfa697c51b0a22142428b8d470492373a3bfc335285638bc6ff800306560a24697877f2abe249c4ab8dc128661ec440391d52ab537066bd82731bdd255e6e082731ac5249e301933c8eff34bc195833505120c8ca15825f02b21dfc48b88ad01424b4c4ab477f9c5e37fc697832b066a0a2449383232856097c04f851b02b614240ae843f0efe49d41e48023251a553497482491b960f846e952e980fe2bb2946c51b0a22142428b92e9251a55623bfce2f1bfe34bc19583350512249c191942b04be027c28d815b0a22142428b815d087e49d401195532a9a1dfc2019559aab237a23bfd54d0a3614442848517251a1dfcaacc1fb1b9d554e040807f160d34be19583350512249ca158e2f013e37fc6a38d391a5e34d40fd8273073e056c0ae92e9269e008c944808311e94ba628d8509087e020403f8b0708c22c22493ce2f250a249c974541d80fe008a493c335250a146c191942b04be38bc04f8dff0a12554c21f941d0856249caac824901022e6a493c927049255662258d62aaa70f2ca0e554b87963962962c33506564b12aa0c2491b9550ae717809f1bfe000c28d833502b60cac284815d031e00f421f934f004649d4942828925d250ac9a4955ea8572564215941d889635c2974c44b1a5d4a1606f809ea4eb0e7c04f8dff1a8e393421580df073e37a419a832b051235cc13989589a5734ac6a34ea18b3e4dba690c4491a4136ee2cf92369a5711246aa494d889239821e1c7ad0335027e04f8e370786000c4a6859f0c06146c284955899fb05640c2494d878625347174955842a17ca4a6cdff0cca38fa47bc07925d220ea3dbce9707c639823bfcdeb1bca3704215824917350f0e04f8dff1a561dfc6a68eb31a32009c4a6895511ee37bc100804d10761edc3dd9291264a01e41e485af1af60f0c9a780431cb23a0c6e948f7873e056c0ae81910ba6008c0218e591ba6081ca2387b1264a23dc1e1c3c3282d25566ff809f0efe34644a683351a560cac4aa85af051e33f46a68d7b1d66366472c8dbb24ea37ba6ddc397010e01240138189280220ec1f387b71d421d8c1e080f11b6133f60fc820127f237ba4aacd9907f20534750494d813e1dfc73b809f0efe34ac759845311ef038c6bd477f9a0a0c8c19a8cfd04be000c2cf8d2b1bfe0cac071828f283a1dfc202894d255217d4aaf85c512aa2c1a3bfcdff01c60cd4695832b051e35fc28d85110a12145c47b85ab0b8e17142e1955f128e1dfc3a58201250a2c44320929291ef37fc07183351a560cac147815d02b60c8c67e825f031e000c2cf85090a2e50ac3bf81f31b76557c47b89558402251e6fa8de908a635923bfcd2b01c650746ff833506560a3c0ae815b064633f412f8d7f031e08fc0ac81f9034e069410a941b0046557c3bf88af128e25543eb847508f20d24154895912c60d942948387286b4ad41c6542b831e056c0ae839f07f650aaa0ec15d02b60c8c19a8cfd04be063c001859f0792507473d839f0b8a50ae01181a70be9507600183c90b3e25342fa85c5275338ac1e88e26929b000c191833519fa097c6958dff01c64aa4aaf832b051e063c2cf860f02b60564288815d034e06949a780230be222bc4a38713069225b43a483930abe25c44a6896306e654c2962c28b2ab937ce2cf8f8d0be935fe013802d1a8933f66958335065635fca0e92c52aba34ac0018d0508ea167c6ff928f19fa4ea4aaf8df2a75308046f04cfd82b60c8c288832b0662145c2e392710be20e4c383871319f937ce0018d05258a11d49478df328560c8c195839304364ea2a15ce7b04362c1a6f9c15b0a2e05740c78df31cf62554011804324c537ce191832b07261c4c6f9934f0086167c28485170e2637cc2fc857903561a9c251541da58a056423b8184a83701e40278e2aa6eb101424d5339a62e35047158e271b8e013c2ce943ea62f081c6e352c58c66000a942c04910ca1eec992928f1cf601e26a5d2c7014934ae00186031a56554c6a54e7b9cf60f6c1e88e54a48700ac0138d349d07081ca234d4b813e38da695c09f1c6e000c2e08d4b1d0634ac3858df29d07170400186030a220cac73487471c661c4c6f94e698b82193a6a5c5c10006180c191833504be144419584d51a56352ca1a851709aa1424aa04d4b8b82169c30185f108ea18b2695c5c100060c8c19a825f0b4e34ac2f982150c061704aa54d2b8a12145c382849a9a4f1b0c3274cfd899204fc1814cf38e2634aa04fc09f19e6349c1e493851a960fc41f483dd19f9352e68683cf1a11349e679809f0792349c68883d526ea3432693c09f19e60f241f783dd26ea39ba67bccf707d20fbc7284cf79a220f846844cf3813e37fc67986631a4133ce6ff83e919df198c73045af866a0cac0ae80d7250a4c7204fcdff0b5e33bc1068cf719e6009c04f8d2710be0eae02780790efa492c33183ab1cc1349e04f8dff0b5e33dc693839f08be37fc19a81590a220cac0ae83f9262e4a243a585d30516035caaf855f17f22fcc545871d0c820dcc29292ae9a4f198c7524cfb8092012c6bc92431ac1217e3318e7e813f16bc67b8cfb10be33f46778dff19e6009c00185a7041a349c04f8d4b0b5617346f4804d27fe)))) (q (q (ReplayFast.packedGroup 6 0x39ba0f2cd4d1a6634e46ad83dd10c504ce75d81330ace39dc6b98e091022351c71d8aed282e1dec3da92ef1bd21df43c38027010e169c04f800703ca217a2b3ce3b0266169c75d809f008e20442b383dd112a350401380790efa1dec3c3880b1a6a35a469786631b0134be0358d610c7234ba69ac09f00d638ec2d38007010e114c6978db303cb180c2e6865303ba06ec11f81e49a5f011c43081c11d92391471d48959afe01cc04f80710b620f74023881100f21dec3da880b076e129c69788951ac92c266c285c91612361a697c3dd0b62027c023881100f21dec40583b7094e1ed43be924b00e601c469788951bb934be40883dd1c764bbc4a386030c5a37942128aff8b1e4b522b3c09f008e204470a8d4d1af6009c57f80790ef61ed42b38db100d637bc2df88648acf35ec6a6809f02663aec03981230ace01c2584c6030e7619422b3ce3b000e2bfc2298eb30b9a180c02385a70ace08fc0dd8a5983ba194a2b3ce3b0c06021c013881100f21df43c381e59b560292099cebb013e011c40883350656490c57880790efa1dec948880b14b20e640f2828903ce01ac0ee8b091c2a374c6a68d7b1b62061ca1f80870ec6159c09983b696130e6404f80471022490c03c877b101616c41db8b091ac634d46cf8087026604dc47d875e9613027c023881100f21dec40585b1076e0e643be8187161235a469e8da3010e04cc3b14b098b222044a1b95731a89296673b8e091a5e215c6e641e5813e2964039821f03ca011c4088ebb15e23afc9a591d5161250dc9fcc6631aa94d2e9a48e3a9d7f027c023881124863aec57880790efa4a4470a8dd31a9a511c72c4af195fe39dc576c3e91c9929669768ebb10222bc45848a5915fe34bc6b980d115d92bfe1ee8ebe94b3204475d8af10a36144403980ed25da0564284851714b24d2c8ea8dce94b329645768b0708f211d41a68afea697027c023924300f21df49488b090c8a0a6442b8eb2a3ab358c2298dda961355247044af19d76490c976809f008e204471d860315e24fe470a8e0500f2163c3be924b25aa194c212856d26952bc60398ebb01da4bb431c881102b22bc452c8aed069a34bc8ea82a507a22c14583818308ea2bfe586953516112bc622f92ed053e0a64579836f03062bec0ac8a570a4a144428b8549108a478c8ed92bf02ee53c4578812302562bfc57c86df09a5559eab38e148b7316e441d81d52b0f09ec6b44ebb813e01bc03982231d75560e6f786631be9500603480ec9d773aec70a8d3d013e01a46b4806f1bba011c40895672802560c70e4ebb813e0cac034833500de0a24039881102b2560caaf8a5901da561c5848529161e117c0ac881114b20d44ac48b0d0abe11e42b18b07269e3aeaac4d25f0e59561e23b8b0f161a14ac1a89585871a491439655838656027c034833500de0a2468e8e3a9bc3172c32948119c76378498b88111a094c5e71b820d1bfd37860fc88111a0a4c5c2e18de10b3e17cc3859582a62f56146f0c81103f24c5cabe8d05013e01ac6f0558590223414ac285c71bc156160fc859f262e55f404f8007037a005c4088d05031e0cd419583310a2e0c0cac28de100ce07c414786030b121a6c3424de19bc208046ff558583f24efaabec0412af94c5e4088d052b0a4c5c6e15585840e37faaa7d54f1bba370c0fe8d00ab0736940a58e32ab0305347194711880a1c442fc554baa963a3aabec5a704ba06ea408c81100be000a408c811007607e4abb808500ba018c0758e2f1ada112c715557780fa000a408d58103f255f4ac180eb0816021402e806100c60394abb8d8f1c5e35b46f08e2b1a82389c1e588111b49560e6d28d8f029238caac0ce372b0237fc1018de0ab030184001557f81b2027aaa5d54b1ced55f60038039013d55ee0ad815d0b02160c011400381d6039400155798b92194aabbc09f00ba018c7068d6908963822abac3c926fd55ce027802d28095576074809eaab7056c0ae819100de008a973c59d006e4b9c96853998b7e4e640eb555981aa027a6a8c3d71aa155460219550aaab019c06b55539c1a3a5c41d8deaaa9b14ac1a8872c9b6f04dc35d8db6aa830d0ca15d2bd283b47941c353f99c2a0f74704534f87d20fc472a533d81a22c1a974d275089a112c73f528d80de4fe2942c52b0e5949d628d85110a12145c6ba9293089235ca6e3d46f1b33477495f4d498abe0612695c2e917b134762e593488eff1b2c264409f800603ac04f40039c5e027c3bf81911bfe056c0ae8d2b000607e410b82131a3a0e7ca0e4d1d8cda39646e98e77085600cc124859d25a20f2c91f92d4929b0f541f08e4c800737fc33680030efe146c284809f032210fc4a68ea123d637fc695833502b60c8c0ae8e59085635241cf8023007a00ec12f8dd31b32092468e4d499af6112c73b4d2b929a000c301851b0a1210fc69595551a9934ae3368dfe929b146c04f877f0a12064421f894d06460cd4109825f000601fc6e3494da50a37fc4a68e970cc63a3a4a6c09f0efe0cd4195894d007a4d3c93a494d9bfe027c3bf92851a92146c2848191087e000c19a832304be371c4a685d301024a224a6c51b0a1210fc695894d085602045cd83cb07c239da4a6c94d1c99371e0ad815d004615cc2c086309a9308fc9468dc71a914a3601e95509b8f4a341248dc6a51b) (q (ReplayFast.packedGroup 6 0x1dec92587b510ae019c6f4883b1cfe180c2e0865304d618b41fc81d490af14442db85090a36145c71d802502660e9c72687811a8e37fc2b38811013e011c03c877d25223a0c6e7877b0f6a0e5c19a832b1ae621b40438e7f051e16e413b8de9042a01ac47990691b591e064088e3b02b2057421d80dd018a35cc12e80490f0237321d3c5b7074e38aa3c0c02b00f21df4925815902ba4b9c42b940a874f23dc06d839f0266556c1d3804d009235921d3c32b073e04ccaad8335051237fc0ae815b074e008c0c7957b11ee00942e288110ca61e021d3c8f7004a38ec1cf81332ab637fc408833502b20cac0ae804700d20a244a3878104ba03142128e27005a0e9a4a3c5c526911e064a386651ca2554c0168780928f05640ae8ddb1cc200ac9738079047e1df4062924b281923de039809f280220446ff85b7013e4b4c0238e3b004a167c0398d47004e01e43bd87b501da019c6f4883b26de39fa2dbc5b7004e350471d81330b6e159c015802d128e23dc83949479c7604cc2db802d02b2057412e80c515da23de22580db1ae1159e015802d02b205746bf8dcb0876159a2dbc04f0266204471d815902ba16dc47b894708760374062823f04ba47549738d7108a639824a3c8f70b6e0ebc06d927525d2114c74b48f78b6e38ec012859f0c0618b405d862e912b005c97a45b7813e38ec01281330b6e21b403280670b82180c027881100f21dec40587b50ca6193c13594411b4221846fc873b1bf521b62e08603066a0cac967809f002a167c2e080170c061624198851710da4f0444a86850d36508c976862e912b00542cf85c1002e180c69385888263021c098486d8b82180c52c809e8b6f2254027881100f21dec3da809f1bfe009447b886d00d6251c2db8e3e928f013c03c877b1016146c28885090a2e0edc4a392931b66112c2568e97080a3a924a3c44908a635d46b08405095a35e247bc04f00f21dec40587b5013e019c03288f7076e251c224883b1bd6368420284ad1bd9251e02780790ef6202c04f806711ee0edc03287b51bea50e46d948f78b6e16fc6fa4895809e204403c877b0f6a027c01280731c76219444a80ed00ce0194aa9844910161ed40278df5273236ca44ace3b004a027c432804f102201e43bd87b51bfe038c43692a9075e4ce2436c3af128e557ca204865802a005c2cf86030b8216242f8864f0a220cac19885170d861d1ca08868490bf4b5491f92d090af109457844c3a58a551a099c1330986215c7158e3f08a635b242bc0070f5b036c04f44c3804a001c04f84c31c7516be003809f008210ec202821b1be5130e2cf86030c5a03043174133804a04ccac08007013e00fc6c74133800e4cfa012c0731c7604cc01295670b5e0f741f783e919ee4d3c5768e4d0f5a001c01f84c28f5b0e7c4088e3b02b20574aad80c51bca037411f825d0b6635c46e58865005647cc42b45af804a04cc72c83e301d23a3a1fcc42527490eae0c78041004500960128e3683cb112c6bd4025826601cc71d81e5073e0fe4012802d0056556c1d543f99c4e1eb40f28133102238ec19a81590656057444a83f9000e011c03482890b5e10ec68e80c5047e097403c92e71b86255c67745af9c1a217c6f543f9912a1eb40f281331c760fe44368deb009a16ba436c3350656347406e82888b5f16cc2d7485f9aea1e0443645af902238ec19a832b1a3a4ffc14443f9912a1eb40f2839f026601cc408833506560a2c42f8ddd1c1a387402688f7007e01046c6821f029a38441fc85af2b0e2c1a47bce3b087620440ad815902ba008c062818f047e4b9c6e1485f91ee557c42f804900f233be3bd87b5088e560a47bc0c710bf198c42f4895826607941cf955b008200fc03787ad102238ec44a8d8d1b16365c331843b1b363a4c6af804925ce08fc319489590220794099858f0f5a4c9c2e9806f00f201240a688951d26217c33180e31c1922560248cfb1ae9217e28d85110a12145c94980dd1d2d1eb633681330f5a2044702956501b635a402494048f5b19b444a43ab9b96088cabe41e5826607941d587ad004a00b4015866d1c7605640ae8aed018a09746e547ad8cda217c4088e3b0f5a013c03c877d249623dc2128aff15d923de408804f00f21df4948924b1c7605640ae80c5047e097442b8dd08f5b204471d815902ba39bc21d80dd018a35cc11f825d0092373403c87ad10ad217e71d8603016602d4020803f1022217c3be941a90bf204471d9291275e364c6e58591034218c416185a51cc90eae4088e09009e225403c877d24965594ab141e583ca23dc42f881107552bc611f80c495db10ec72848f7805a33ba0f2c1331c12387422981e51ad122560168e048acf097406241e581ba3aba099c09f0266019c0f285672b0637722b3c811013e04cc03381e51d762bc42b38895004e4fe469e4895813e011c40880790ef61ed422386451c7d159e04f80471c2a35346f78eb3004e23da0f2c13301c638ec301809f026601940338ebb1022159caac81e51cee37bc6d888632af23ada0f2cebb0266159c04f8047102207943dd93251afe01e20f2c8111d7604cc2b395591c76180c04f806500ce55e40f28de91b5a015c74241e5813e04cc0328067008e20440f2802700f21dec40588950cda37ac6d788631d3522566d188611c41159e6a88e8f07ba) (ReplayFast.packedGroup 6 0xa2491780c70c7247740bc48578366215a959d4a729ea1d12957c061278d4a0614782890b9a49d603081f4a4a7170432851dda3ba53c26e9c37f1ba5490e09482ec9b4314d46d0523f8a4e10b43964eb7855e395490387231d6d48d61b083869d77040c75d51fd8a6652c28eac2b101ee0b528adc32f05b945061a2872a9d931b7c3a54ebf824605da75dc09502c13ade157920706f61c946b94eb3834a098a6e9c64d0c96374a757c6a90e953a6e0e18e9a9d4b065c16b4e9ba13651ac86a4e938e4233aa44ecd8d11393a3e98c921e9d0b487ca2781769d07140c28984449cef065c16d4e73832a376a737d4f1250205e2732c72d244e1e02730c32705a939663928239067539561ac81b30d420b5a726c621045209426e7c0c31b9d39160ad82b1240538fe29583511c66059205fc119017d38ce91391f49c5f01ac0f94e2b822604640114e27a3ca05ca710c32f05153876299843c9c2b0d94a0e88f29c2347940bc4e098c060982702c359065e0b2c12f4dfb8ada4d626fcc12f02a137d61978321066a370a6f9c32f06420b5a6f7c12b18ed37b615986849bd70b5c16c8043037524de49989370b1137a63108ba69bcb149c2958ad09bbb1b2c9c14ddb8562008a6e9c3592406487415985889b0314cc6c0849a9ba34af41b794de9b9f14dc0b84d9b8dba366a6e6c28b1b6e0a3a6e5c37f0e421b7436b8dc3a43a494c19d4db386c636ca6dbc06703e936ce1b08bda9b630acc19d426784ce0b726d7c33b243a08e42c44dada83a4afa6d5c417081a018c9304da389d2523a6d0c11d02e1367e32685889b371b5c2c44d97847250226c9c4f50941363e1b092129b1b1ddc1c34d8ba3ea040c34384a09b0f0d940bc4d85826e05da6c0c513087935fe1ac811d018605c26bdc61f29cd35e627a811d094135d60d682249ae716246b881e90601099e19782669ae31b1c36885889adb06941124d69846a09826b2c3512615358e38e92ae99e714d467942f1879e0bc26b0c3452a61357e1a6953484830d1c1204b098d462c220f2c1e52a95356e23195209aab0d24a3f4d5186b2524238fc03727b5014e02993aa8c031c7c30047eb873a1faa241c39d090520fe38f883e8467062c1194d19869a34626a6c36d28e11e061a887809a9300dca054d4780b651026a2c3e72681350610192ee90c301644304d3d868a47f23b0c761259934e68ad86f10dea450269ac39f2ab534ce10c9444878b01bc1e24d2786e6478c8ed8d269a5f530c956838c9a4f487c0bb86a902461332690c5211a3b11bc2a44d198a5254e2680c529070e1f0ca9c4cfb88d648d267bc5250692138c2a392472a5533ceabe85a7037a33be08d817096130abc08e82d895e30d44295879523ce0594a4691f495db076c9824a598a760df43a3495786b2056405b92070a0e05c24a9c12923952536292854690db11ac4364947a56605da47bc329063a0982479c12b02ed21b626d854a90cb1c742a492af108a18e48f192ff018e05e239ac547255a1cd2431c37b2899217e197831f034a0982046c28b051e0234a43485786b251ec16b47b786b20694a3d94908f0314ac0b345b18b4a55b2178c5b1005a163c178930909be4e8c9bf42f1805a4cea177c2f106260bba2dcd27f02e916de1888836888f013422345afa4964f422b3c5c30e1617da28dc4e509c6137c65943ab82b605741d544c38b96193a21dc55d0ea90e9e03280d682633444680866d1a3100960128d0502620174abf413182620e9c001806301d60fee1fd8e731cde0f7c72643fb87f639541e98e5087f70f341e58e8a874f04c44088003066a1444195851700c601f4030805f00f60a242658b07275a368c6d082731ac107562ce81d482630e9c098806300050fe605d862c826300946828131000507964a68e6f079e3942098c0eb02620fe440883fb03ca19b473741e5902204c4075832b00c20cd402e82890a22146c02f8e3b0a12145c0f28d751aca35841ea844910c62c2494941e590220fe409880eb0656018419a805d051207941e783d51ca10fee1958061066a01741448e091c1a35a41ea81e580f64cf2098c131004a346407581311cee009468c8e8f03ca000a1fcd577074d079602e81e483ab00dc42f4131804a04c42058d04826338ec2cf80250262171c2fa85f1042e33ca098ce3b0b3e04c42e088651b7617d404f825d03a7039410d41319c76009440883350a220cac19885170516075409883a700ba017caaf807b2112170c3a5830109a6074a1d3c0251a0904ce01b859d25a104c60128e3b013e04cc01c85af026104ce71d809f0b3e0094abd862d087604ca0eacd011c1238742618e091c3a0174aa341d396222c2c6db8b028267027c07281319a1a3484688402582624ea40398133013e01a40768025026238ec2cf85c5079217c40e98e3307ce389a0e9c32306561c4c1c981591a9104ce06d8e3b073e04ccaad8025066a0cac1448947026203a43db8e2f07c611346b841319bfe04cc71d802510220cd40ad832b02ba0e9c2b381d5073e556c1fd93fb05123474aaf89510046011c03680e906560cd4144955f129e254c19880790efa1dec3da81d30b7234e46b28da102620bfc5ea41d38a36144428485171aaa37d494981d31b65075671d802502660e9c2b385b71bfe167c4088e4d0f02027c02380790efa))) (q (ReplayFast.packedGroup 6 0x529a942c3510f2a479c3c09285012a5822b1fc4df2c7b04acb1dd44511e558e63cf88f2a94f529c95f4279a3c61f7c3f3817304f20baa13ec643055a0db438e82992c2a08a444b87a104f958de2428d26ac3b488439647398a565634426427d8f9a1ce4b0e827cac6b0ab4b0a47158b3e169438a4def825237bab19c36b2c3158c60ed938f10c558be29a849ca3ef0d848fb562d8a7a1d22a7cc53d29f158ae0cc8b329b9f0d746e755cd82525732677c53506ba02f4677562980d649baadac37b2b69589ea3094db261e5144aa9562586da04a4a11d42302ed588e369813eac271884b09562184f6428ab0fc33f059134f63108d3cac3b0ba40bb561b868a1cb2136c26d05d51a062e78680ac331e8c3f19242ac2f0dac1b98c80ac2b08a41a38766ac271a3c3945243855a490aa0dc37328365272b08d1e71af53a3e1bd81db06e62bb474783008f8f479c39482518f8e1d9c15f8250ac1f37a46688623177137a630f8de88183069c060560d84be180cab7560b8d96578ab04c60f04c5581e08184a29bf3137c6fc5605869204343eec7dd1aa906a60d4862b04c5580e01f81208183030412f560186f21d3c1c955ffa44a1fd2afeca672b670ddc1aa95b2abf70dcc6d655f9856e0c02afbc1db06f64b12afac1db06f648ba44ec3671139123e24786849fd73cbc7f58147208157ce39182b9067557c62be85830c9d39be8f191db1cdd57be2f795ed89ea105aae7c33f2bc1480690091f50206573aaf5c34b1af557a69d78d54abcf063c0c8821cab8f0c6415595c6abcb19043228c10abc713ac99455e186ce0e1aaefc7f323b652729bcc39926f1577609581509d9318e4149469186fa3b22345c68b0d2215aaaedc5c50b1157663228458abaf076c431828d28ef0cbca3b537980b64de46a355d58bde088aae9c37b03b6574c3d3889b243e53c4354863929fd574e1b9955b02ee031c09195c9ab92218aae8c37d0d9a1d3c3a355cf8d0e5012710c17502465414576873b1c41475e1ba874f0d9a475aae6c36b2b971f7c8f182eb02e607040638288ab930cbc5765441a8821e5aae3c301038209f2a97d52f2b4957161b28382ab6f097c2d395b6ab87079c14455c185e60a22adfc235243656f613080412b77168c0de55b98d324be2adbc03d037956d68f191db1d0a0cbc73755b3846a489444b87a11cdd0a0e08692e884ff0a0c18a827eab6317ccad7c5a1094156b62d085f30af21a9aad5c5a304c556a632e872cab4f183c220552f8f3a224490a51f7aa5e47da34fc69f0d32367aad2c52b1aa9568e2e38db6aa5f54bc1c155a1a40241fc16191f4ab3f1fd491a522586a214ac3ca91e7244939be1b98e6eab3b00ec0904d8586d63612acdc56d0d4d48963c092250e59527e1b6949eab331e540b247dd8f2e1f7416255978fba1e8aacac19920fd564e2d086a6ab230ddc1c9558fa3ea14acac6c88f0eea3552ac5c69f0b114cfe2958351267e1e02ac3c209040e3c2aac1c3a309355606020803f05a9505ea0b87f2aaff0d9ca4f5577868209426cfc64b1b3d559e2e6864eaacb0b6402182d6aac7052c869555f86e605daaadc37302f1556608f9262aaa714cc2228513094535261e48d489b83048c6e0554b9d0a1fcaaa4d1e5257d551e26e8c9c848b091439454898d0e5222a9cc5a30b420b6aa9ac44b21e954c60818170aa4318e4063828ca9eb13a42429262a9cf16943174119823206d60da82daa9bf1744374489d913a1cdaa3bc73b28ed53360c981910515532e0f394cd00ca0a32a58c86b0ce152a629e874aa94f52a417551dfa9e20dcc8ef549184163bd2a46c2d5287e06eaa43d229037547768ee92bea8ff169c31746a1855e1a8434d8d7290e31c94438547b8e760ceca3bc285060151c624284e928cb14cc24d54578b3e17cc9acc5770c5d0b968ed93590e3a0dac8f191db02f20b9406387e7044e0a3aa27c53328090b961b6921f05ca05da6d8c7231b61513614782890b9a07d294bc533252d02fe29b835b017d511e1a08388a88b1e8ca20c78f02a128465088a15004550de3518535286d50a6a1f942905a93a963438ea49d0b0dcc8f191db1d0948ce1be9232a87f0b542d482d8a87308a46e85437823a5012397c5270c3e1cba18dc7a70635508e3d1878f029d506e44d87a711e5505e8ed921e839f0d9c1c441cd839e0734a65540d80ca04f2a05c11705b150262e39270a80b13ac8f64e77820639daa00c6cd06054ffe8fd91f4a7f7173c3724dd18c8a37429fcc77511354cfe3ce933ea7b71454283849c84a71e643e48252a673170499c53af8f860e1a9d6d45702ad4eae02e806105114ea6a3b8392a74b3c0485181fd20d94e8e2bd85810c9d4e662e68650a707177486a4e8f8d52048c747537f841a080485453598c7253c29a7c351240137b624586c50d3637b298cc373263253c2774cf3904123ba2682d3171a094d2e1e78f1ea58b0dcc9625341855e0bfa969c09525a53f567808fd5028e405a732c3510a563992719ce330f014cfe448872e9b471ba439e8da2a67b017c09e533ba5c217cc99cc5c30e954c9e197825e9aff14d46bf530b8be64b842e18744a60b170c3724eaf8c723aba97ac5db0ce94bbe1b98d4d026e4c62976c37129394ba61a8946524014b9e165833aa5a71dd43c052cf855e1b3418052c5846a) (q (ReplayFast.packedGroup 6 0xf348c74037806e23c207dd62501f50756894911907ce3c120d1c19904a503ee5cd85e901f6323c07d85eb0bd22d0c153870721bd03ee38385a30b3e03ec892915720fe187c31081d481f71c1c38587050bd2168c2cf8b9b034603ec15390de81f7308c8ae915720fe187c31082c3190e2e347f285050a66126c22280fb0186580a0d1c2bd0b1644948ab907f0c3e188401b81a2ae471e549a757218a661112b2ed65d29915896383870b0bd244942e1914528f30f341f38f11271244c2073c0e71ec12e6e2cf85a30bd21c14385870728f22e6cb12571f8a5a126a956c549255a487ab12d3a92c4a2e841519711186e5a260cc905eac4b5894b8f80eb03064ea4b4497112e4211c48d357219772313c668819908da41cab12c18300ee138426e8cdd0da61b2c2508c7f19d6040cb12571f80ee3c22282c5130a0a126ab8ec539291d5c6e296849b2e33142c2b257179fbe44fc0a68f0cae2b3c3483c81fd21555c1e78690d7040e41e25cdc59f0e0e2e6c8ab568981d637a6072844097371c1c3858b9b0e0a17a42d1859f2d121884b89970b1bd22e7c26d9707173937a627084dd2e0e2eba5cdd6890b3e168c2f487072e2a060c310861f1bd24ea42708b9a9bd34ea46f457158b3e1c1c8ab570980c207cab44c70b0e0e4512a3cc5eb0b3e17a438587072d125c24b859478a7530d549d454798e0e1c2c38285e90b46167c2f596892e1245148ab86212e2a5c4c57a84d70a6651e457c571595f65c4e05d8262ae13060cb84861f22ad5c2659d8b4909c24512b44c5eb0bd21c2cb44818316862d642708b4d168611ecb84570d8c462bf2b84c46d22655a262f585e90e0a167c5a1870b2e1a2d6423897090a66128424d81030a26111404a816914d65a240b192470a895c461a996c107255c3e0b2834d15f95c362cf87070e165c2e23b852f26621592b84c4d716aa5c1e29994788ec30cfc15286210ec15c16094836b2cd147b629684e723d9099e1ac81a504cd5c0e2958543248a47d2b80c8472b4f1e548f387812a9a0254ad35373aa6618b43929372a6874d3c9a18176adff35549a188f2adfb0a94a234d8d9b1a2142a59c345054a1884a5994468ce719ccb7dc86b10955be6271854aadef0e1cb27d64f0ff55bd61bf8744ade717141df56f1a55a152ab77c4f50bc61032b76c37329395bae19f8386a9070344a4156e98e3a08a43f7c7ef29e55b9e26c85469ba303446e856b186e21cd2873d0e707d20f74870552b836e06e4003856d03e90bc602782f09af31a8c6bc54cd86865ac2375c7030dd537962918de496130d6c584448f869254aa15cc2b9091d0cd619a80250c1e0c8c132486586e62192046d4cd0119540e1a29502a9cb0db4a7255898a465622b6dc3432db557ce0ad95f290af168442b54a5a94a151ab3ad6a32cea5b9678b83e11e615b8e27184db17615b861a7872aadbf0d340b356dd863a0c0ab58c34d2d614e360c8938cadb74ebc0b34efba1c63bec1e890eaadb3489ca6956d786ca23cab6ac06b260547665788781065e4762b69c2b30d3a1a1243dc36510f55b46b3c85f6ad9f211c2a456cdacd61522b65c5d30b115b262708ba2ad8f0dcc6b156c589c6138466156a5ad4a08341f490cca1cf439c1e890eead4b447c1e8912aa27b44f48694efdad463c5cb528f309df33bf477b83cf1df15b0e1a68164acbb597444d54a5a94a2112b60c327063a0b5ab5fc54b256a0e2ab5ec6a309455aa60c796a8ad7713d420a56b986ce358ab33d6671c055ade291852116995ad6291852515955ace19782af1b995ac61a88b96ad5f002c1588117291936861ad8da0a54f122495352f985664be2b56c3e922d534061a68d00accf341c1068e38a6ff4dfcb3356ab8686059ab51d6a322ee0f448c856a983260982b53d6a31e2e5a961e78f20ad470f741f49162839f0d140e756a18246133ab4fc60f00495a761b995149eeb092c1248f74a27b3c24106913cad3716842d182d6ad334794a2354b986ce52e2824c6b520914dfe9bf969904063baab4cd37f1e155a5e1ad8e7305b20b5c0c78e2aad2b14dc21e569386de59a2b3cc18f2cf11de63bc8174ad230d8c4b6568f83560112b46d58101895a2e6c289cc816b02d401152a785624a9ab44c5230a4a29aaa21c5a72885095e12b8174ad0f1a9416b56858a4614942908ad4a5f31a7497c568389c6136c2708cb4ad031274169849aacff1a7416c4491892a1242a05c69d281536be1ac8daeacfb0c743a5567b98c2361465056798322086ab3bc7951a3159d68c291a107ba3ca2b39c37d0e9559c61be86d72bf159be1a28386acdb0d0c1a08345150159ae9348176acd3095c0bb4e1186ca38429dec721055e4ef2b33d09b1dea081486a566580ca019c9a056638a46148464c5661a3c64afab2fc35b02b2376e90e8ddb0675597640e8548acb747ec1c554b9868a52e27abcf57049e418ab2cc3652caf15249348178acab080c6a35653a83a05e2b28c3652a29593e40e854aac9b138c37f564ba1a63bd40a68fccab17136c2718c9e8dd316142bd86e884f30dbc13c46998d32562a129c0a10c46094c68c563b8256137c1b7963aac930dbc47954b1a9622262b23c06b09955916a6d930f0881590ea288fccac830ab40869597294e07f4b125597855a0d2408692bf2b2e0b12a53c3730252) (ReplayFast.packedGroup 6 0x33e62ea85cf1d7a3b347368cf91d8a19a47124cf98b1e076417887250e4255f42d3862d28fe35747128425047e00cc96a8801100a1ed43c490651b1247ac32a8dfd04d659522eacd130baa198c71245d59a2633e468986a90c72173c1d78d0b0baa15b421d8d250dde399c68b865b1a1d345e2e781d905e21c943168d17007a101c9f14d17884a599c984885d2496198c1d4cd030752381a689c5cf1c71342e6858d171a253496387843a9a4755147254d13831e1c8c3928589112a173c68986631c05344e178800f03b21c946918d131d6218b4b3384751201348e20380849a2f173c2d38d0f0cb6344e32f8e169a1f173c75886631c3510ee390843a9a17173c7518cf98cc6384a2e7c5cf080a33d6ba882f10f0750849ed47119d8e50846ce45cf81c603a417885a327be173c6ab84531a61173e17885a327be0cb419b828f0e22076428c83250a1e141c28a85cf04ca4f74003891919ea387c9498e631cba3b022e7c02705e2168c9ef832d066e0a3c0ec87250a32143c28385150b9e17d4a3f92a9084a16ac11f8cf51c3e37dc94982010f0533d667a84531ad533d62298d67040209d4583471181d60bc428385150e2233d49ba85f899eb141c28a8d2d0e26126a388c2f128421c449ed45cf8e4a18b22d9c2f10a32141c21f957d087907662d981d92e72173c17883c90bf21c4cba045cf8b9e16cc0ec972a8c8f5d143238d0e8d6f4b9468983dd1ce1173e2d985cf07ba191e1e78d0a8b9f07642d997431a1d16ce07585b303b20cb419b805d00c20a2439086550b9e39c470586651d01173e196833705121c8432a85cf1ad6114c70f45cf8e4219542e78d770cca360a2e7c7210caa114c2258e988b670f242d944c183124de21dec3bd098239d41e58e8c89830f7c1e68e70877b393c72983d31cad07660ec89711cb607641e483bd1bce01bc9c28292877b070432c82939cc6198c70341d9873e1c9419b85190e460ce4287832d0a0e1c84199818f072e576c2c783e909824dc434085890b56172c2e7804700da01a403183bd19f20c241498cf519fe34a469182e904f606245ec8be103b2191c35b936c8b9f576c1f4818f09824dc41e483e507c216cc67f87230e4a0e7c2c485cb0a1e141c28c83390d0234a46898d1705e20cb419983c119f20c241748d2319fe0cdc196828b1a06080c2e745b385e24fa2260d5db07ca0fa41e485a90b4e15b42c78397065a0ccc98e93eb008e01b4037806319f233fc68b8d1f1a4a33d42d986591a4617fc13d96cb1a520bfc26056cb831219e4174856b0f7a0762aedce3912e3063c2d195da8b9f09d458144c18e461c842e784c085e30bc47168e03031e25c49b885a70ba61c9439096cb12e2085471c56cb8cd2198c3278ec0a6e31c94391839f2d950bc6b968d0712e2085471c83dd009e07e47018e2905e24dc4b2b866d0dde5d3472557498e461c84ba9458d8b1a4c243779748aea71744371534790ba492c9a357518a0e145424d53fb8e461c849fd53478b1e0fa49a35371805a4dc2ba7c66d1d3150b639086548cb31c9419b832d0e42172ca1682890cb15d36390973d0eaa5d2e2b18e8cabb71c94391839f2bb525c64b88e28ae9338d4b9e8e4aaa8b1c84377843b2e6525c6b9682232e5a341caa28e2d07a2378c19b832d0e42063c2d18e0312e2179c2e0828b1c8209d4ba3c64117f125c67018de30e4a0cdc391832d0e421624ba3828b1c8209d43208970ae8f1c849d155458e4a1c8c0c7839f2a8a38e42d195daaa8b5cb4aa246ed885e4b52260c4c10dd95d161ee974387d2393aba0ce891cda0f44696573f85d236a2b9ec7210ac21d52b9dc6bb1c8d5ce6b9c8d171cea0f4472b5739ae72342c1ed8e4eae730f341f38d0e8deb1bd47235737ae6e0f541f08e4eae6f39c41e78e52ae6b5cd41e783d91cad5cd673a83e51c9d5cb610c8e3901be084cb968e030f6a378c6a08d6eae671bd471a572dae5a380ab98ce1f0cc2383ab96c85b043207e471c972d2e5f1c94390866309863902b96c7211c5a38a4b2b86ef0cda38c472585630ea95cae73c8e5b07a2346a733c58f0b1a399a8f9c5bf03f6014c8f98132ae53092c9684f4d84963d32b93c46f2e4b187cac456578b1e0f3c9845625859650f2b01c705260d4e76299939d0945570619795c0a56b151c95a9234a8f3190c6b152b986ca4ae2a1cc0d128714d761a786212b11374e3908dd2a5e7148cb2b4d4586aa4892417c129288a4afa3dcc35924063964329470b80be4d9a1d2c3a50e163c9a3c1c05320ca1e243dc425384a6463c8b483df232d1c2e8b483e7232d0e961d28f3507a245f21d2c3cd07b63c72129c25322fa0f2c8d34253875e0f4c12940e781721102025c70721be449438591450e0a45740738f111a8a20243c1802d28f2202c85783a5009e012c898902b26d617bc93943a580f207e41d2480b809a080403c471f905e12fa1d2c14b24e640aa073c70721be51e4382870722ba44942cc85c301ce44ec0728f6108560e94400880910161db438f960325e644c4031935ca5e719948ac92f3215e47ac2258fa2a5e716fc9795603894e2224898844b27e7037c7d1471f83f208649f9907e81cf03ec2e184090bea51e4383912503f2086483f871f0492039aa3cc707224a1c2c8a285c3079251e25cdd12711e30f3488d4253a2ea))))) (q (q (q (ReplayFast.packedGroup 6 0x240624e889f8d0e040c71f40f387465c7a03ac07501e614b421387a103065b5c4e246958e4214ec906442787461e548f3934f23ea040c0e5c687094501d607984a709aa2bfc4f7852b0e3627ec2a388470f2a479c9a787811a3247d4aa68103005e02542138099124a183c21786250c2a1fb4240847f0d0e227c1ca8021002e003c00e84f91aaa1bbc4be869504ce4f9c4378901271a021442980750ebd03ce26a8aff13de227c295871b072a008400b800f003a27cc27389fb0a8e211c3ca91e7269e1e0468c91f52a9a040c0178095084e026449286870c1e10bc31286150fda19ec07987eb107200146aa897d04ce4f9c480938d010a01d603a81cb1dd92bfe5a5845f0abe2bfc4fd4b4b8a56216c29789fb2e02151a2a9c55d0aa61ffa57fc54b2e06211c343879523ce4d3c3c0954d12e3040c04a89038c1e554a42dc3a12a4610fc307880b812a39923ffce6b1cda153c906478387420e8c299849b1c3a10fc343860f012a4cfa388c39f07da0f6c8b046f78a26387237ad105096a402a376c0eb01ca3dc4839824921ed1b9e3018607051d1ae6941837b12311a068738ef88cb30d3c31085230e59178638185a5260d173e1248031085a067c96390648b2b165437645b3841243422d6c5ad16ae177c65d45ad8bba176c59f45ab908e0e322c6c3b90991159eb9986f51d5110ee1a892132a990ea670182f18406378a0ecc15f0309075e26586e680af0ea40ec806f0ba625c40eb807300ae117c995926109d2105a0ecc2f1075225c40eb805703b2199c72d8e171be200b42ca842908764b52178c567075225c475885cf00ad075e0eb82f112e2382c02b845f0b6619ac3c18e7c85e30bc40eb80571cf2159c3338e7c8acf015c22f85b30f050bc602b845f0b66159c17887831a3d0bc667a8063007a0bc42c6456783b2159c2d58e5b01be35f40728e171cba353a2d5c66700ad163620080848acf015c3338d1a80af0ea44b880571c710ea60eb8e2c80af0ea402b86691c05130e71a86f71c85015e0eb80571c5910ee401880a80af076417887250e46063c1cf897100ae396c758957d0b4e353c9b885891c2e00cc6f885ab0b963ad413a83c101d6346a1e0c201009a4ff440540578e4a1c84261805685274cac32c4057831e015c14993710b4e4cac1fe843a85270a4c6ef820501d6340a149c203041a03ac67f40578526015cb97858f073e076439285190672143c283818f1c3e386c2d685a70bc21a046918e2280af0764178885d2496015c70d957d1a7e00cc57f84250f05015e42d87b510ba492c1cf81d905e21c9428c83390a1e141c0c786631d8255f42d38d5726e21a040198df71d96015c6da83c11d4e1ffc996871087531c942d98cf103ae39c44b88d0b1d21075e67c87250e42159c73483a90b661e0c0eb8eb10cd6385a0ebc3a90b661e0c2b381d705e20cdc19287210d56163404a82650d7200f4a4346b98cce10ea355c725066e0cb4390864f0caa1734144458d83ae0bc48f5858d0d56377c10680d919fd1aae0eb820504060364681458d9a7e080c69d45678ace0ea42d987831d8219ac70f4567875216cc2b3865d0f06198475845678b461c94316865d0cca386a0ebc3a903ae16cc39285672ade397a2b3c3a903ae394c3358e0683af0ea42d9839903b20bc439287230e42063c2b380350b1a16540eb85a319f210a459d8b4d120a240c5a792d50b1220042d585e30b82170c5a5865d0c223b2c355885283af159c08185070a2a36542c685950ace00d41d485b30732076417887250e461c840c78d0f1d2210a45a6890512062d3c96a86110b12200432e85ab0f6a3ad442992eb0b9237c475c86b903ad343e2c686670b1a0ea4685c6691c1d16361d485b30e4a1634678d56f1d2916362b3810327b6159c08183a90b66076417885070a2a128c2d4858d1a1633c46878b3b09ea2d2a687c2f103b2342c67884631a1e2d042798b3e9a1f13d42788b569a1713a4273908499e30764178872119e2342c6878b3d09e2118c5a84d0f8e421abc5a284f108c62d6a685cb4f0d5e2d1a678c5a90e4a18b43908eb126c645522c6c7250cda18b470d4567875216cc0ec82f10a0e14546c89421093633e42b3842b167613c42358b488acf33e41788d9128421454283849b075216cc0ec87210ace16342148b3b09ea13c433387551d79175675885cf8cda386a2c6c2f1284217542b384d50b9e38f40ec82f12afa33c42c68d4e8bab0bc4761957d1ab1159e1789421075e342c2b385d51a1e55f42cc8ec28acf168c0ec82f10a1e0cb439083330a2a102c9f88b450ace134c1818b3d164a04ac35d8db89a1f076417885d52afa55cc68f4d0b8b46076417887250e461c840c78429167624145a784f509d213c42c48b4b168e170c35787551d9d33e61d48e308b1b4d1c2c646ed80661bb23c1c7252add17562d187250c5a354a2e7c0e51a85111e075841287530ea426a82f10f060ea426a97508877347c1068e1a875338d472583a90aba101c3848e46880f1c843aa43a99c52344c2038cf90baa173c22f81d905e2348c0758e350aba1c84b339657168a2d0c59f885d0a46492c6b1830b2b125c9c33483a8880f173c71c85d5080e1c9439095671c81101e67c8e3508761bbc20385d51c52111ca168e40888f09ac6f18d07088e08143da885b2cad) (q (ReplayFast.packedGroup 6 0x15cc2c284251a3224dc3168eb2969716042bd85730042005c0078585003a2d2c5088b4f111e1dd49a78d19020624dc1ac81a522b648425a7c5810af615cc2c2954d29a6183c759893696970e841d1853309461114081860f148f2d2c9a74a19855e0d64a6046e9900216042bd85730b0a28649a7879d112247d4aa686870c1e1ba44c787b7109a24da374d34f0f3a22448fa868706a2057c0108017001e0e8c00e82bd0242128c29986e89433200450c86a3021a263a50cc1030b0215ec2b98021002e003c2c283a3003a128c2998a11021a263c16d81a5126e26ceb6c8d1892b30d54b00480180ea0f2423d8801108e479caa6860f01d2216e1d097209003117c03a87f189c2152a3bfc8470a951ace14f929a8c2f478c95e45958a561fc4aa644578abe15842a685571d3a3a7c906414f9d16158c75540f3ae963ab203ac075029e13c4079414f806a115c523814f10b601d40108017001e00742ca8533142204b443486170d66003c010801d002e284452385810ae603ac9d1862d0c3e19048d746b3aad2175c30f86410cdd185e0a7800f0042007400b80350a66284409688970a12141c22b8a4700ea13d430b84e928de28a44d992ed0efe258a2cac03508ae291c03a859509ea185c274941b1451115e01a807506a2008400b845709ea185c2748a292a5e263c3598501084e04fc3d08d851c2a23cc4d989d906be0d4c1c98b4f280d1ace00b8801111e1dd43c08095013e01d401a845709ea185c400888f0eea1e0404a8901269e040c27487210742483424886b292030e84450c53308ea10fa400c07507425534307880108ea3872400c03506a2008400b800f003a1ba66bd8a108d67003c010801d002e00d450883510dd21acc3ffc79d112235ea359c14f001e008400e8017006a284409688690fea54bc4c7885b06a216042bd85730b0a1e0468c8095085e24dc35989d906f21d2c31c862d0cde099c2ee890c8dd3142451487210dd21dfc4b183510a5638544ec836f2dfe23cc4c7878d8f420d4c3c1c2af15e11dfe29585810af615cc2c28783111e1dd468c8d550efd1e0e2c0857b0ae61614a6988430eff24dc903898e88af00d41cf83a319ea1e842ca850108ae28a426495370dbe048c4d9836b02ed16561d1890088af129c0078021003a005c01a84a91422216c03a83510a5616042bd8573073e161422b841b0c5a35ec30f888d111e206c3ba8433269e346404a8103126e128435385951d6617cc22345958af615cc00b8dab19f25472254c3a324c6227c24b44958d0e38fa22bc03500ea0d442958021002e003c00e845708ea28446bd888f0eea4d3c08184a10d4635544c74457806a216c1a8852b0e3616042b9839f0df61e0c20d862d1af6187c4429189234612a4414408b873e0e8c3bf403590b614ac2a4808b006a01d4423879523ce1e04aa680950c1e072e23a84408117053c0458847025b1e548f38781085e5532045c85b0a56152201ac85b0a561524450814f10b601d4295871b072a21144238849249e20ac3ca91e70ee24d3c3c091f52a9a00d42ca8599039633d440088051432135427487890d12283c082812d014a021c045845708b220a432d84b10dfd053e24a814f10b6154c03a852b0396211c2a48d0a892f14ccac14495829e216c2a98075073e0e8c8ba9161092a13d48b5840d0e0e45cc2558a29099214f452393a30c8245c224ac14f10b601d429596cf039713d467a414f90b6446c42d8553029e01d43c687ff1a1e025423a875d10f2216c68181cb1432211c42591e710d633d49ae9215092a125c49489831a8a099c4ac89050c8a344e14e92169a1f216c2a9814f0a56546c3c04d03adf2286243cc3512e4d1ffe42d852b0c1e497caa641cb8396040c9a787950f3a211c448854b23ea1354343958283970e8c0e5888f103a54fc2a541cb8746072c8fa478d90b6154c0a780750a5616042b984750c5a43a48c186692302101467a96ce8aa7154c2b185590ffd154e8ba8e531ca233c20a7c55310b601d41cf8a3b1a16103c2068cf500e6175c3c68879029d154e42d80750aa6340c685c3510a56008400b800f003a11d4a568a109a0701d4274885b0aa60e7c2c2917522c2342c6878fa708a645c49be8d0322e5343e7288e5300420e84a1d8493205e3f9c0a380df1e29340e1cf91611452008400b8d029a170e7c8b08a290042005c5a791731a0712d409f902e969f15ec2c2873d0dc5154e2a9856122e9216e03a885b08d62d3c22f86fa969f2d3c2358aff09d21e84212852b0b0215ec2b9858509e233fc44787750f0234646aa8095126e263c51485810ae659244b1862d27cd1ace28485070d6533fe1a88d7a8d6748d41c389b306c6481c4b1461789e228ea096c0970c2e1d7c429812d076a1acc25e485b89e22d3a37dca150a66216a0a7c6fb02064d3c0a781570f3a048c26f8891145247d4a9b86870a02560a37dc39f0746128424e86870a021bec38086a909be13245144cf9810617ca5a7c46b01e6117c2c085730042005c007801d0f0618b45088b4f0c3e4482678c5510ab64832515c4e309b628aa57fc3510f2a479c91f878080eb2bfc4fd852b19e2152403a884719eb1e548f38d8b269d33c657f89fb00ea117c231878313dd2406480849a969f10ac2148e649697489caa64aff80ea03ce1d1852d01e6) (ReplayFast.packedGroup 6 0x3a641fd407599e205b45a58925073e103c49285810af6193c03a8a1f14aa11943208e991d2e2d3a03ac075030616042b9862d0af6193c67a85ef02fe23b446588bf114e190430f82a7221d33d62b9857b19f133c60b6892504a615cc2c0862f0a5e0e845cdc0bb087d2d3e67891b2924b16042b9892508ee18b2492c017124a110eaae8442924b015c19b832508be060c23c8261138a281c50594cf12492d2e1cf8b4b2ad6104a5a5c16d140e01d40bf88c495ff005caae4a118a7213224b1ca07029e2312494c46513dd0fee494839f19e246cc1fd919e92530e7c74b83fb1cfd243630f86211251241610481fb21891bd637a90ec91e314e42654869a1e241841278f5288c322fc0a789e4833f0ddc971416d833e0e7c23083d302da2e6a230c461073e4462230c19f079a0f7c0b684608e23053c52045978b2e5ca20cfc19f02da1c42400c0df1f651c4688e83cb22651bb612581328dd303947b5416d81d605b22acc37d2bad135e072826283ab09247bc416d83aa05b41cf912907a244720eac39f02da0f6c0ea4497ad460f6c1f883e722c90fde29e851c874b0f341ec8f1882db0f242bd839f07ee05b4b5383a51e6105b61fb816d073e0f242bd83cd07ca0e9479143f782da15642c08573073e0fdc37483cd09ae125c50a862d1482187c79246e9892e0f24374855908f50fde2b9857b07921c441cf96a71e6217c42c083a3092e126c280862d1e661bb41fb471182da16042b9839f079a1c4424b862d07ee3c92388c5730af60f241cf816d079a0f9479185f10746126c28086ed809613220b6cef70af60f2478b839f1e260f6478c816d074b50441d243f7941e187c518416d879215cc2bd8f17073e3c4c1ec8f190bea0fdc2ac85810042003c1d184970942126c316816d1e3603a40908ed3057a0934270890c811714f40454559873e5ce42ac83f70dda0f341ed8d0908851bee1f28f228ddb15641fb839f2e721bb468684428ddb15641fb839f2e7239ec2214559873e5ce42ac86e908870e841d184428dd30e7c3748f171e420f2c79446e9873e1ba41eb83e322c51ba61cf916b07a246122acc39f1cf634522a9c36b2d99109e32c88aa87f7282c225844923bd094e2979522829f01d409680f3884e0e7c1d083a301e6115c2b0854d0aae0f2c7438e890a3903ce213839f01e6094c1fd845f0ac6053c1e68e8681e7109c1cf83bd08be158c07983cd1d11094e1cf83a1074633c412984438ab2153c28e4427873e0e841d1855308be109c129855b0aa20ef41fd851c884f15842a685571cda39ac906412d80ea0e7c213812d088611841ef911888c30e7c893444380ea0f4c47843f78e220e7c400412d80ea0fdc096844307c20f2c1cf912b10d244c2221c3f700ea04b41e5819f873e44a2096c3f70886109c03a839f025a067c8c283d1079e3ca48d08219042e41cc85e90f701be1bb48f98fb2833f109c03a83c90ae60e7c0cf80e5075a544c23083d11e5e1c4c9658f2d01b6114c76c4461812a1e043ce88912a9a01d41e480e5084e15cc1cf918f0e264b2c8c5865f1df50eb61f4934a833f109c22180750b0215ec2b9839f0b0a1bec0cf879d11225534a69860f085e24dc7b483d1079e098c76a82191ee5067e21386fb088614ac2c0857b0ae616149a78d19020624dc6aa898f034a0d64908832f05a904b60fc8075073e152c423879523ce04b49a7878123ea553401780950b32183c22083ad10121db40cf90732b4a260c0d28929049a43ac77d83cf043243e21fbc42708c245d41cf916122d601d41e4857307ee039406d8f151f4e0f748b687132596114c8b843f7884e11848ba839f22c245ac03a83c90af615cc1fb8f1507ba1ba48b643f788c2109c871807300ea24148b7896307ee1e624b1c42708c224148b7807500e6438c7b1824d088614ac6aa890d0a96212c1fbc81507ed24362c0857b0ae6161449b8eb3131d0fde33483f6920b16042b9860f0c5a5534212888f103a152c37d4461884e01d42c08573073e0e84482890d22ca0fbc78980e508c24b0c3164461884e01d42208460921b24141cf807522c621a48b4490580ea0f5c4828f1d01be112c7d6490580ea0f541eb89051e32037c2258faa920b01d488e88698ae60f242bd86e98e2617c2230c021002e003c00e846108ce2842221c0750792005c0078085084e01d41cf86e9088620062548f1307a63c52254c3df079a3c7a221c3c90af615cc1cf84431e523c547978f1f079e12a2221c3c90af615cc1cf880107960f847908f2708863c8a400c3c90af615cc1cf8f1d1e2e3c4c1ea84431e311ba62138075079215ec2b9839f10021ba442387110a960f8c1eb83ef22d2458c22191648e230f9c38846e980ea1e548f386e90f02553404a860f088201dc482480180ea01dc48646e980ea0f242bd8573073e2bfc096871122ea45841ee916b0953544c221c7130bed109e03a880101d6110c486842700ee003c010801d002e284448683c90b0215ec2b985f50c5a187c2ef8f36884f200422180eb00ea14cc2138869121a117c1e485810af615cc1cf83a101d2038c22285f50c1e18bc2ef86810cde0a74153863912c64bfc4ec444381d6200403a83c90b0215ec2b983a10dd228eca97898f01d22d2c34391f5111e1dd45a78a150a6612a422284431ada18ba5a7c5810af6))) (q (ReplayFast.packedGroup 6 0x115c3888475148204b426a8545108e21448f387770ce5037611a833b0af615cc0108017001e1614132826101ba0a249eb81db034a0aea339c235148216042b9862d10c211845079659029e396c1a180c7054e48d4144867303b626ea430c23506aa03a4132477f88ae2bfc9d1871101161c8409684f90a7a4834299847a806b231401a8a068ce7229c0a78912842715ec2b98017001e027c076825f04264f5a22bc457025918d6339854a8747015c13043958efe18d20b7c103012a058a096c5810af6193c1d1839502de01d4388816d002e1184aae812d08ea290445f80750e22022c46f87211202239a096ca07025a231226cc34d049a059a1d1c39502de05b41d184d908ea231226cc3a302de05b40a78475140d0e8e2c0857b0c9e01d4388808b072a29042c08573073e0e8c31688df11461cec39f8391099213644738a1f14622184b7344d98b0215cc31680750e22053c46588d10c3e136489f48a3872a01d4388808b11be16042b9862d1146239c465861f09c646e2451c0750e220e54520816f08be053c50f88a306aa1524526893e9147053c50f80750e220e542c085730c5a29040b7845f0a92218642387951a3224fc0b785810af603a4684480d94aa053c47643958b0215ec327817d00ea0e543a0c71101161d721cac0750e22022c0b7839f0746038c07580e9072a28ac29e8dfd09910e56390816d0b0215cc1cf8fbd232e45f479a91071ef601540438e5d23720e546dc862c872b45f4016839f232e05b41ca8021002e14f43a0813f2376412c43084b5101a228c834416f80ea1c442bd8573073e4e8c0458cf902da05bc4e2817d12c505be9d1816d00ea1c442358e79011615cc3908581070239d44628159241a36e40b789ef0c5a1d7468f91b09cf301d4388808b02da280429e873f13e613648d34e7582da053c5034e7188d65be270fc3a10a6e030c21f4cf9881e33e42064d5f8c46357a46cc53711b137f603a871101160e7c0108017074628ac26586df0279283e47388cb13570d146bd49a58a4a37f248ec9ab2dad022e4d2891d011625e670f8e75141e0d141a58978941f39c4b938a0f139539d60a7852308c223446f3c46b1bcd39c61d080b90a6e111421f860f08be56224d2c91d0042005c4d28021002e34b409f808b89d6022a4d2c13d134a0e7c1d1853d0d96134a736c4db1cd7148cb8249a588d6269470fc9e51462387c4d5d26910d926962918549108a478c95f89ab06ca269248ec3790e9e39841bc874f02fa0e4c1aa891d08d622ac4ccd35d11cd24763a78379072616042b983550c5e003c19e802102fa04841d083a30a4a2664235849d09aa1514423879502ce02542228d5512392666292874f06f20e4c299846b123a546c6aa491d923a2662734c74f1ccf0de4730c353072526ae95f88f31355397e1bc86cd06060c7c7294e5b8a4a0d0c95c4e578a460d1495c4e538e9e4f3a728d6110fe922fe0a788bf11960d14b934e4f86ba263a4b6d2bd115f22bc0a7896c9c83053c5184e25873e3894a8983cf1c7b0f7478a4e25873e45841d691869c0f0e040c24de789b6379cb6b4a0f86ca381c5078e2389b604acb344e1fadae28c2705ce0b1c1f138c2a34e0b868a363267bc3651b192936b3b88469203053c1a184e319ee151c4cc884710a21e543bb81671c16025448048df91be053c5264e0b829e0d0c0b38a1f246a02844dd893f070e481cb484d6b823a35aa2d9c5b32269381e2918521143d37f62a28df7a48e123a6f3d2690a8936e60ac8537241936d61b796fe9b57138cb824d95855a581269dc463139529062928521119528ee73083929453119420d945893f71ac48aa49d980ae4f5a4c7c0b72435055e03b8156926f5b5c095944491b302e421f471191b227643888d3a91b31c4446c89fb0b0215ec2b98585067e0d044c78d43126d27ee38888d902fa27ea50ac46529a127ee51d89d90e22236452095570fe61fd48f191e71af6285405c890113f605b427596d7145128ee4ec871111b228ec4c78a411aee36526cec7772aad36566bd8a151b1702e46d04a3b9476276438888d90b0215ec2b985852aae1fd48f38d8b126e02dc52083a10d1e210c6bd87290a3e285430784449b17276451d95570fea479cb098a409b13553491094f09acb08a414c8d649b0753cc6bec89b0f4e4af26bbd1fb2aad35ae1d185352d79359e29b80b902e1357619f8e149ab30e8cb174d5786fe48ba6a7c3451c29350e05b8da09a7705f446c4d318d6a40a268dc3531a3534b6157837d280134a6aef95e09a4b1ac40e190ac9a4741ac82e82011dcd1f0e3e181649a3f45d42178f769a370abc16c46359196239c2c08573001e007406286351156534c313888f23063df440e842b0a95345e1a292349a2b0abc687c37505fd1dfe0a78a1f0b0215cc007801d018a18d449f80a11a323d9c7be879508521dfa686c46310a9342e06381749a13486c3294d038256234267ac0f309e2258a678c1230d52133a48ec35506a624744c186271abd2d3e1be92ce9697048c8e548bf829e22fa492c53b265d14c60688fc0837b08640de44438886114c2248f90888743042258f9280eb01d43908017088601d429d932f169615ec2b9839f0e9a17c42f98083081d0fee0ac85310d2901d62c0857b0c9e05b44928cf100ea282c4f7864108ca) (q (ReplayFast.packedGroup 6 0x132a480c32d06660c0c48089298b8e085c93a490181be2402489c1fb1bc524062878515099a2402486c00f121a17949b2490dab26126a480c32d06660bfc6d48337065a0a247238d6f1c6a380c6f184af04e634aa388c7070e2123b63318ea707ca398a473c20903f637c246cc05711ce23646ec48e7849609246a948df81ca097a46cc24d1a6d21765a28d83160d2036322864118151d6632297468dc71c8c39085c30dc516be2d7885c8e231c8c39093048b0b1214273849a8af7003c1bd8235055e481c722815d066a560401196652b85155e1bc94a88a7f0cbc19082d48853420483940b5801e02ac05a40b1801e02c493b43fb9e0a3c2c1ea8f06873f003c2d3956c84a7003c1d5809e82db002c98f414f801e59c46cf40dd81ba053c7b884291ec9053e216842f22d503768d18f79085645e2045d1e115c901d63f99556806b11ac2a5401786ce11ac3208d62801f005c03a83fb0e22022c29a872102b2483429e8a2b006a2034235854b108e479c42291e3029e003c4e889cb11e60c2c6bd89e4801f005c03a83fb0e22022c29a872102b2483429e8a2b08d6152c4288777108a478c007836502f25b5c06380d112ba19cca62892e806b005c03a83fb0e22022c0a780dd138a00d45004075829e061467a8074806b1c840ac83fb0a6a4834388853d09c600d44f9854b01e749a4b6b40dd802e1c840a7816d01e61c440c2808b02b2037200bc017073e139c388814f09aa13a40c280350a9621148ed94c30a7d00d622f803504a514fe00b839f029e139c38884e909aa27ac505836508ce152c4288777070e0d1452a439f829e05b403a8711030a356408e839f13d6267c505833f101a289429094352aad0e7e0a78075030a1c440b68017073e271440689cb1a7614842ab96c6873f0dcc6ac811d00ea1c440b6839f0a7e1fcc422857b2dd625f22bdc80d071a1484ae789828a7f478c8ed91cb19e2532221ec523068a00866c68546802f053c007801711b213540108711030a14fc0ac8535241a10f41968337018e0344147895c804313c407989f2802f236400b871109e613c40798a012836282a00bc021002e04fc0a78541030a14fc0ac8535241a15ec6b589788af7053c2bd839f0b0a1d643718e891b7e12d476748d9829e01d438881851ab204744bc48d186ce59ba457c53b0e85203623a80348ef30d0caf04557829e19044f543a18a7a523a0a7c17d0aae1de40c18711029e152442291db07422034a798865115d053e0a7877983061c44291852502fa239a0a7c17d0aae060c3888549108a478c1bc808b001e237c271970511a2031c3bc853d0e961b7c0a748d18742003c97f896c8ef31de4a9d8e411a05232e1b988f309b65462462c375280d22fe27189a486e30dc4a3c48b99f36588488a48a786ee48ba42dd1c5219609d488b4581816e097a2b9c1290aa5053e45c814f13750e860c187110742117c45385250b0215cc317814f127e546c68c96df143e025442d48ab8d0e1c02453c17d11560e8422f818313321c42451c37311e5218629196e0872b4e9c1ca820903f642a242ac3712dd11dfe1bc87448c631494697443d946228d4291969c874318c429986310b0215cc1d0862f08791d06063969c8d2b093c12490fa8c63155c2c085730c621dfc89b4557830611ac388455581b60a3a2a1c76f0e590e8e19b83a288c30f541f78f12884f416482f82011dc90e5684d81ff21a9094e231846713dd04b61a993ce818b092c7a7401dac3a53c2007c01d0e2211ac00740358742236200ec00f08be4e8c00e852f04a65a7c34a401d825a13c400784691252003e2ab8035274604b400783a1003a0e541fd8543018a11dc9d84395872a00d409684d50e2215542a588510eee211c8f3842708c224fc339c3652df915561ca93a30aaa155c01a83a10ce614dc05c84448de345748a786f122bd19ce0ac87110e421dfc8d88535241a14f40748da112f1109e0a784268aab155c1ca8035274604b439f86730aaa1d02339c721241a38ec3bf8017074221522abc0350b0215cc31745438e4214ec2ab85810ae618bc1d0920d088a1dfc71d439582fa4e8c01a8721025a16042b98017074219cc1ca87510c5e150c9068e3b0efe2156aae843c8a871c4426a85330a8622ac465885511cd150e299851f0e2213540a7893f143e29342a1477f921a24fc3118a1e872b00d42c085730c5e05f409684d50efe14b429983950e211dfe3bf81830e211dfe01a867327461c84906817d025a135400b83a12aba38741ca4673a74614ec388873f02fa00d409684d5072a16049d1853b0e22022c096853d09f200d42b983a108ea18bc70e40dd8a6a483429e84f8806b00d433993a306ba056439085810af61614329837f046a0cec06e80b702e2368412f80e30512486cb1281db19e503761ae81590b0215cc29b862d01b919ce01a835d0b0215ec329898f1c3e16042b9862c88af02dc0b8403588ae00d40c24213818e025407640358efe0d5411a93a306fe19cc22b871101161c8409684d50c7216042bd8573073e00d410984110be6218405d80db051208543168d6890c3175c1aa82650c1e152cb7d866e8427037c1aa8235042500d61aa823506fe1c4404587210af615cc2f880351c4a037c109c0e504260a223bfc5810af6194a339c5810af61dfc32993a306fe) (ReplayFast.packedGroup 6 0x1a0498b8130833b03a4678860f004a481c12e837702d208d467a856d0b3e036c144819d085207d493a924900d6104c5a2818309521a041d08a608953125cb3a84a90fab0e947894681964a2d0c59f8e6d167910a667a859f0851067611a837706a633d431580db0512167c2b6858b19e2183c0129207007e3914046839304ba18e411f82bd04d60674214c0e51ad906762b084d5070249d49248411168a1a0415487d525220674214908520e51a063408b3b167e11bc31a4b45968a4354a48905e968b561c83b820d1dc929865a28b432b66298267ac37719e2183c012823506a636c401f8e45011a180c19680db033d33ce173899f0b821032678c3530666015c16b837716830e4c39081830d461d5258bc21d072a23ba589d70514e52c46157857b0e46015c1d185b105ad2c1e3699630960b51049a74b03a83a05da580c52d24b213c4289849c95ff172c23c928895eb0d1467b46c98d921934b7a4a55a3ca4af2443c297110d293626d854694831b6c36a82e6929b136c4a64a3b868a52d2518c235146128d611a926514630a2490d839f04bd1f0e1a187c30ef128ae3ca91e72401289608197228e8714f43a14a1f867e14acaf44a0fa88a05da505c79523ce4d3c905872a940f520c95e4a01867e555a12dc25904b60cea4f9c5c30d060b9a41dc201107527be12680a493d715dc15785790ada191a4f2d4430881274605a955293971884426888d111e1f243ba95771cee4d3a4e2c6cd14b126ee034928a933f180c2e582e693330d1415395c489a314e42684545acd615124c7c605011e108a007c00f23dd260e007969692fb003c6d74979801e39ca4b6c00f1bb5258e007965e92bb003c7154699801e1a62350c00f0d4124360078d9e8d3f003c34f4881801e374a42ec00f1b851cce0078df48e1f003c75b470b801e366a35bc00f1b950236007808c8757003c1d546ab801e55b22d8c00f0b61191e0078d728b5f003c6b84589801e499a1dec00f297d0ea600792f6865b003c97542e7801e1622011c00f004508861a98a3a83bf077c7dd844b2329077e224844d1f6106f601e81bc83af5cfc6f1405d83ae01741de81df01be341c1f78e3083bf038c0ebc5af077a077c1d481d709aa175c7258057066e0c9419683330e121c3c18082d7043a0a241108de31ade380c2b08273161e2c345808b03160a148c1a592b484430cdc196828900ae175c10e833306020ea43a982211bc61c847238d6f1c060b9c1398b11161e2c3429186632949088602b8333064a0b5c5898b2b1652380c1a586690a8501760ef83bd0bae015c10e83bd03be0ea40eb8e4b0c8e1c841de81df07522d145a181d709aa0cb419985230a8e21148ed805d0d520c04592951f1a9a2d042758b3c80bb1c841de81df07522d140eb84d51686148c2a3884523b6017419b832d2d621ccc7648b0680bb0ef40ef83a90bae015c02e82211686075c26a8e4b066e0c9406d825f15ea1b8c1a7860f0a86191e2b08b3e8a87148c2a1405d877a077c1d481d70bae392c02b83370e460c94199805d043a4d9c16a8b170e221c3c35385a504c22bd406c86e283bf0ef42eb80570d560894b33864703be1c8442e46ab877a1aac07597310cc65d3a355c1df0d55191e1de864701d64cacb9b46ab8e4a1c849cc4647877a4cac32345af9c965cf40eb41df83be16bc8f586aa8b5f075c725856103be0ef499585d7066e0cb4390828f01be599c07186b716862d1459f85918a4634ba0efc3bd0bae015c19b832d044a386400787230e4a06440ef85890e4248a22b3d3c7060607ba261c0f726f5075e26181d7077a24343858e290ace38b42c882091c0516462c885af2611159e391850f0e42145437788810acd243699581d691db221496644c391da0ef20ebc3bd03ae130c71a83f11a0d130e28385150986126a28cc3451b1e4502261c3bd0bae015c0eb82210e420ea45a28333065a392c2618b410e060c04592836d0d0e24343ad8b2d16860d1472585190ac6363c8fa872f0e52298459d860f2d2924363908b4516860ef472583250ea62cfc291890d0cb24b5c57a860f07452436442888f23b6207439b86610a91130e1de85d700ae075c110872107522d145a18e4b0dde5ccc26186870eae1d540c08a6123ea2406910921e8e17015c6e441d7865a0ccc72583bd0e160bfc02b85d7043a0ea4ba881d7120223b6b9a82931c520f944768e1283af143c39085150e064fec0eb49018e422d14196833305fe2c942878515099a5cec59e470b80ae175c10e85070a2a1c2c24e43bd9c72392c1de8901121924fe6838057040e3722486ce4b0e46243446c9750921b003c02b87250e460c9419982d72d361c3448685890b8e086c2fc490d8afa5b4246cc70d2b251c4602b8dc91c860b0c6c846e380ae23646e28d3f049e386a1dece39066e0cb437183bd0b8e085c71780df0d560a3a1dece4b0dc6240419287250e460cb428383330a2a1c441808707077a4b2c2fc85752d3624321dece4b12ba158c37189010e220ccc196830126d6170c19b8721051624fc1de8a091b06254249fc00f0e4a1c8c49f858892bb392c37189010e220ccc19683010e0e101a49fc5a12ea11c4628785150e22503c2648140925f007c09e46e39c961b8c480c7132e791b8e725850f065a0ccc28a89010e0e1c4437182ff2656)))) (q (q (ReplayFast.packedGroup 6 0x160c2ba83930c5e075c17895e71406244448486210baa4d720ebc5830aea18bc02e8191001a161c0ca88d90e0e17bc18086eb0dc6380c47388f911fa1c4472384c303ad239e072893e8dd706440c788ef1c06244c6e444298afa15d42f94357823a38fc45242f18322063c1788e171b8a07fc6ef42f18322063c17888e71ba903160018325032a063c16b8003064a2d02001c429000603141ab46ab8e6e19742a4435792760d5c454852b06a6246c0c783910d5624e424a89331a5616aa355c3530aea161c37786eb0d4e1aaa501c191031e2c5a355c39122b9031621480c50007064c00a819500060cea062c39108521aac07280c48a2f18844db40c5831e145c0628f590a2f063c127824d20d910a635585171ab259e46b183532cf210a46918191032636346b980db14060a244a2829521bd348e2ba85870d4e06440c788ef10be348a214d67906a610a44778a03123510a61a996790322064c00a801f1ac636346b980db14060a242148975128a04f409481c31ff536360c8818f049e109a6b9c191031e35cc12584269ae706440c78f511da207f47a34d598726145e0c9819507220cec00a809f012a063c0c8954f02b259e40c188a512221e0428b89090a561e5448788471c1d1aae01286ab2439348e6918d59214207f477f497ba0b6080c84648c1a0f2435c1248f5e8d570d5c1a98191001a00540c788c103f20e441ca897b1ae603ac06f80850806007c0068121032236340cc86ab1fae3dfc7e68fcb23e63f626c6c18f1f1e41ca6b9c35311820e444bd8a0386ae0d4c0c8818f140635c62138d699dea07f484d4a038322063c213801f001a04840c8819903f6081c3558edc92f7063c0c8891b0306262c15193a5031e06441ca81f9001a0054042840b12f6264427190d292f7160c2ba8015003e10a44ba813d0c5e04a481148c19ad2358c1ab8353067a01cc460897b030635c451e80830a4a280c0868d5509c24eb26b8c97b1adf14acac6954c92f7265404181830a5625ec4c584e10ede5532460c8e30106060c46088d51ad711c4ac44d698322063c10d8d6392220d5c452852b06a623e46aa87930f3a478c44892bf242a23f4214890e946f28dc4c5868f1479356610381fb1de5343e31696a88853064400a801f032a0dd42148d0e9aa74a14acf4d2ba3ce1e541a595a09a1f06440ca8d0e9a0b0db4b0c92be82d3498c0b492c293cf38fc45a4495892a05fc0c189e7003e00340908d05021a25dc2798d5306862614b6b91e30fe634ac4bb89c5246a25d24f3c495030605fc3a68d591162279c45d4d59821a25dc4cd8d3f86861e6a24ac17f0306007c0068121092a341645888bb09e60cfc6a98e151199279e19f84f30e9a1544aab8e1511d21fccb1b88cc892b05fc0c1801f001a048424a8d3f13c214ac9a7852d0f26478c682874d1c7e279c3438373280a5bfc4e64d0589e6354c68289cd138a23cc1b989e69a7f0d941a48015003e34fc2798d53145a04fcb6b812b2dfe1e847e385290f2a137450d8161140602545804d538a5a121424e4d3f86ca287a69dc52d09e6159224ac977132a14b49a7879323c65b5c4c28495280934de3fa95569a571de44cd4d1f88e61592684c6a90d96487c4744d07854e473a682d68b1341340e20d941299f3007c28b8193002a065467c833b027a04a41c7902a99f3005400f813d025236a267ac3492bd133c644887772dd52cee29e960a8a2f005400f8517027a2cec0948da49677007c28b800d02b22c9c09088b52a7a25d228bc32b0322005400f81950a2d2c9e0ca818f0d460b5a592c6211329298697d87f290bf24e4375c91b0d1e24ea355c91b021a22a2340c7070be517de708838a8a2f0bfc214d62306010a3e18e82fe817b1c2c95240ad86f608d4147815906ba0cec15a82b7146202b405e802287571194a4543a183b64a720f2d13f0de6454a0cec15b02ba008c3d6952c826333c41bb8353072608d4722813103ca145c198851102b20cd4ac082d505b202340c781a5075615eca1893ab033a1bac68281830176036c074828900d6134c1d083fb085211945a4442988c62c9c531812909b60dac292966887432d1c5a8846307f507960f2846b046a33c41d0837706a64874722813101ca036c07483bd051201ac1fdd01d1fb6051c783425d851e1aac14441e587420ddc678920306a648747228235072609748e8885f0366010404683fb03ca4f7c38980e501d20ef40ce840e87f708d412e91d103660e8467883771c8a0104046888106a648741c983fb03061d5407280e9077a0674b5d43fb8742036c1bb823519e2481c90183a104ba217c8e881b31c8a0104046888103060a24a26806100de05f4074842907f62d6cafe8b58885332f465f95b315910feeb5283fa84bb0e8405d81310742097416d85a506ee18b406d86e6874333c49038377240608d41a9921104be06c41d0897901a651321d0c353046a0ddc6d883a101aa28c21d0d2ff00ce229a0f2c2fb25c2229a098c23519e20d4c1bb81311c0a0cd419d419d80d201bc144413186ee08d40ce91d106a633c4165833b07564eac0d282d30a22142428b96a90af606cc01f8e45011a05a41c980db030603a414485cd249201ac24d813109d2134c27585f70e7607946828a608263492409884f905f61042098c37706a60e4c27a871303ca) (q (ReplayFast.packedGroup 6 0xd9c12788e3068a14e42738485070e349c3f942d1801a007c931850505a2048245ac933119a093c29d88e3068a139c24295570fe6478c1b28b03257e048c45a89498dbe1332499cd4f11c523563f991e323b623d2463c3452aad22a6471824f092a22a41a2838b0fe6476c27983651c2a2c0c46681230a72342499448a991520d64593424f91c60d140c788d5126622a41b29727118e02ec12782629267238c46a8523286a0e2a454c9331151251629183451aee210a49cd2452dcd24ce150801b114924be2908e0e922f148c8a04915ac6e1fca487d3ff070d23f6b30888491f3137c35a86fc91eb556ca9094f091cf185c43b48ad8a72139c2b248618c42358242dc4e30fd3148c2a34651a69e175608191ec8a2f137c49b435789aa1282178c27b04ee4272171c48509d6126a163d2350fe6478c4a94295891e22b2138c8c7091e25fa127c60f1ac109067e48f3f049e3f4a00dc01b0481091ea0b8778803759e400181910326006c06280df05120a341bf95f08037579c2f782470e1a1c1cb3c8015003e03ac06f801b027a579c12387070bde1c34b3c80eb032206540c783012d821254868846908d627da00dc003032200340c98015031e006c18282e91342247c4d3827113065b0445a8289136e252411489ca84e312544d7847121a1091eb3c81f90b0615d40c780e501d6037c86f862f2276455c83f8fa30b9e3d820ebc34f2e4d054e1529110818b031448b82a51295031614c829f1241000e0018375018a0c7467c81d6818b075c062800306ee0dd41bc835f063a15f400a801f0b0e1b94138894112de293c0a9813d03220ba20a9c229032206540c78295122a59e404182d500e60b1c5048103025213947fd8ff32052369c0a982e3048e1e3c3f442718b0e000c1bc83750afa1b940eb819104e20b1c174d0dd200a0ba484d42c7802a24ba138c18f00060c74062819505aa0b5c2c3837906ea15f437281d706ee064412082c704e224e469288ee858f06440c7896511ea1ac485681fb20f909c614a81030d0e0d5c48842418aea59e4af3857d10b5075e062800306ea0c740ca818f05ae0b540818687136e04744f340c580060ddc1ba85750b0e063c0eb851704e21a9c062891f12ea252447e8295033241aa062c51700060ddc1bc80c513360bc44a040c58aea161c12082710d4e000c1bc83750afa1b9428b81d706ee063c0628917128a259447a81990d624262062c5750b0e1a9c16388ef121e23e41a780c4858f06440e190a121960a54358893884e3090438d81d700060ddc1bc835f092a175416389411236245c499834b055a148c3958651110a476c3f382710e6d0b1e2ea851700060ddc1bc82c713360bc64b788e712290b1e120834f0baa125428b81d700060ddc178894511ea257c1568199058e2182178c2f1052a1942178c5d50a2e0bc447c46518baa09040eb800306ee0de41af85830afa19444da45d58a2e075c001837706ea06440c7891f12ea252447e8295033241b4835870d0729145e001837706ea0de42c1857d0aea175448f89bd1292194428b862f2a1d216e04185f08dd741ec86d824b22a51756375824103ae000c1bb837506f2160c2be85750b0e19442ea86e50d4e216c4a0829912dd216e2c185750c5e216c48b89650c4227ea42dc19110b61ac414c89388bab1bac12081d700060ddc1ba837906be12542ea95e70bde254414c891b12660d2ca79852328e925460018377122e257c4a88913869e18846b546eb8482075c001837706ea0de41af85830afa244c24a86512bce175c2f785d5136a245c4af89510a461baa2eaca43133617544a049b58b0615d43178a03136a2c94a8649b5855a26d2501ca030c8644543869112936b1c6cb0a889729e5244e2be85750b0e1b9435391170322428400a801f05d204f480942f180060d7c17846eb88e21884a4a424184821baa473c191031e0a540e1819920ad1bae001837906ee25bc4a0829906f20dd44de8129003e005409e90048483075c00183770dd6245c1ba83771292251438e8015003e04f409482410f42557a120c37506ee2524156834706be1f6c3b3824120091bae375871d00060dd41af89b7127658d44ca46eb8322000c44b835f0f4205e4063835f0e6e0e3c45841d780060ddc1ba837906be075c49d8a51132a26dc178896883af000c1bb837506f20d7c38d81d7133625044de896f069608a4156876704f9075e375800303ae0dd41bb8949002a007c09e81292055075e0eb94f2916318e445c827704ea3e523f7c4e12e09075e0eb800306ea226c3d387ef257e25d23f7c8970f2a000c1ba8d9902fa123c45a46eb871e000a2eac34f0e3626f44b782ad0cb2141e11492de83af075c24a800306ee0dd41bc835f1266290c4d7895f13160bc6156871d2c2a09f63d092be83af000c1bb837506f2217c0eb827d0c1e0de41ba8377069e1754178868f133651bc44b91e70e5a553429188b1030228da178c5d5069e26442838a4e84fb161c1bc83750afa1b941bb827d069e1754310915505e226445278965055a215213eca51132a26dc13e89688bab26d434789748a0f2594114871b06be0ab43f742f18d1e266c358897483af29445248995136e25a41a380c584525392001c003018a075c0be801f001a04842ba85870d4e141c28a84a283af031424a8003064a) (ReplayFast.packedGroup 6 0x8d414481e7138e272c4ea833506760d5419e80ad24ca2714431894516422c0c09183030dbe35745aa494586ca1bbc4a28a5b0a5627cc3ae8b1d2582388c58d49f386ca484c6bd954d13e62c624a2c3650d1e2514aab890f0fea299c8f38d7b0e52298c4f9c60f08ee11024f3c37b2a5a08d414481e7138e272c4ea833506760d540569265138a218c59b8b152a5e297a4eac37b2a5a08d414481e7138e272c1de815b06760d5419e80bb012a02b493289c510c627544f38b4d164229ac294836519e9279e4ea836513ce187c58c8a1f14c5279e4ea83651cca298c52d8cf11af5275659b8b2f14be273630f8e648b6716cc83949cb86f61c8c39092650e4a08d414492290659271e1bd831f056a0adc1de8a34938b0d6458849bd868a1e848f191e70fe62114b0d83890cd615224dbc3430fe61fd48f18795239605240b249b59fba051c78446958d2a3d524d7c37d28ed096e02b825a874b0f6c1d243ad87c20eb24d3c3272b81268614c943892a30a644a8499b80ae4f62456c52d115920ee026883a832b06544f944d189ce13424cac3552b2126461ba929c8b0b14b42c244c3807e130a4c7c5a12c050cde19483369317015c9f049858e9a27121d1c439131d06f62d181bc864b0c941d146e58c52365a128c34704a107366d186e4831306240e6497f8626571a323c37b0c8d1a861bd86a092eb0c9cb59496f868e584a4b4c33f23ed257e1528d3c92a30d3c726494b8566502a42bc59f10ad1cce1b59242866f0cdc399494188ce1fc249dc53d14821d1a48fc3790e9e0a423fec5232d6e14945358541017205f46d08b3716420d9419f8b031c2a048c0948b5516561ff45af88b196761ffe3ae92c08ffb148cb5b852514d605f459b83650172368459096eb0f8754443f9477589121272168c36309fa1164a348825061e1ff2138c6171089007e48f8271003d0a564588fc104e64322138c35507f1007e48f82952d520d74168818f04c60254b54835d117627843c0879d1122064c8e882710a56210c4ed91f50d0e4a14423849513aa22ec006801f024225344e684eb09410a563e1891f0ffe183c0c781930b020fe41ac8271053e063c0c98581018a093c4b4895f2a9a223c3ba82948fff183c48f87ff012a278473280b711751ffe307891f0326063c12f835d06b2278445d8d6f12ed1f0e3e1891f0322064c0c787ff06aa2486490819e8fff063c0c985811176278449d87ff0f3a271c44880bb2c1255323ffc3510ffe24ee2958193031e1e046aa8095241e25da3e1c91f0326063c2c0824f031e064c2c083432aae1fcc3fa87fb23c61e54942881d0f8614948e591cd0292151a495c37f0675248606d825e8b030d742c0491f8006248400d82a711dd235646a955687f3160c2ba8193031e097c1fc96a8806300c46a592d0923714a4b6d49178322063c474c42703f6081c7754657853e195ca7948e3855a587a46dc53b0e9123362918a3a916b0d0c29481649153190c98c485fa96253c23e1c0c5147909c613889768ad71a4c346856a8b0f148c71142d1818a381a138c0c5049e262c4ca82d10f8609c4422884723c61e548f391cd122e040c343885f2dae2612138c8a904e21a1c2c389169153003400f812084e31f0c292834304e222a40b342718f8609c4454c79323c6217c4a6898490bf121427594050da614045a584cc84e30d0c2c382712a99161e4b7889084e314944a68985240214cc2c382708f8725d41b085250686243c91a843b2db61a1c3fa860f012a1e548e681030f86554c4bf47c38686063c4d98d531235161e216854885a303144c5824f132a26441b285250686217c27192b6818b233427388cd049e03141688587116a06440ca818f0f86236c471831d06021b7c4548a4e91c7063c4718965123d238e1a18361246a238c48748b5818a269a2c3c0c5119a15d4006801f0b0e266c168894b049d0b4606288cd049e06540c7836513420b4416a8103116a0d0c0c9818f070e1fd43ca895102c122d61b283430b0615d449d83871a021fd450d879502c2025423b862f08810b4646680c513420d6449d8325064623341b28539049e340450d852f090a0b4428e40c5919a093c24a8b27063a0d640628343116a24ac3a688e892570a44474d1cf14a122d649d82a11255031612788cd092a2c9c18e835911d20e0424a874d018a0d9445a48e98702125429c818f0522250406288e89283250429784770ac919461c3890f0fea1a1c3ca86508bab1a1c2ea4941944226cc4a049a7919a26862ba800d003e161c4cdc6a7024247b242fc52b0686063c1c3890f08765b6c3fa824d250a217a45ac18f11d222d24c1c5db076246424a5c35911b52336127894b119a14ac1a183651c2a57a44c2496f86863672466c193031e25bc3c08095241e23324b7c79d112255343078193031e4744466c36511992596152965b109923361a183870fea479c70a88cc924b1d344924951812a097a4a5c24f145a24ce1a18e149257006c48840c58322064c06295f1051523a629594b9039e238e34387f5144a0b6a45ac52b296622d446dc195031e0b5c44f82d4919b213449548b586b225023e1c367068614ac48794890f8522a61a18d370a56063c3ca91e7269e47d442181030d0e0b6c4cd424f91c60d1445488db116a23a41b3824f1a522332127c8b511d2))) (q (ReplayFast.packedGroup 6 0x14ac44d8a4f032213c4aaf88b70ea21c6c1b987530a56149c28f85650a1614344c087a7113652740c08169122a27224c0c8cf02d2283248acd5d142e35e44c048b7832222b23a9c39d073613fc3d481768ea306443a88a2f08f222b23a8c4bf14a614ec0c884f108f24cba25fc12b096f190498c4191873a0e6445b875114a61c7448a8a2f025612dc525875313c65b5c6ae92ef26321e8c8f189971372190c92087f3055e25ac25f867306f61aa449e929d0606074c72a806b02da56e4abd8190922b22dc48a818313c5245645b875114a614e42788b19122a1de23a8c8b70ea21d344f18a4b164627cc5174b23adae137c3d1924113b527ce45b89f3163305fc47249f3890a22dc3a889e30a7613c41a1899daaae1fcc8f1836516064afc0918949137119461b28650916f060c45b44b78732137c25b8b18916f22dc4ce89f302fe23ac1a284f10aa2385446784851a4e2c7e3f988c69637020caf749f3933a26fe0bf88bc933b1c6c278839d073614ac1a888290fda1e4c3f988850f424d3c6aa872b257e040c343899d137e04acaab91ed139d26feaaf817706ca27a24cec10313e6557c4ce8d1b137d27ce0a48397223922de38d839d073622dc295835100ea14ac3a687510e3627744f98b19873a0e6c26f87ed105a276a4f9c52d0ea214ac38d839d0736273c4148793269e040ca9348b78e6222dc0bf89f2916f14ec278817f06ca0d1470a8b03119e048c09493290dbe22da58bc6df26512c564758b118a562902530c60f247929462978d1e949f530c47548c9a8ca2322520c3450e3628f61ce839b00eb20a403a4a3b830627a251ac52b0a4e23224f9c8bd0ea223aa2cac61f0b2927ae29d874d0ac920ce35a836b026e251a25bc4b710665bb24f0c17f119d276e1ce8399025612e24e8c479073625ec1ce871b0fda149c295851f01a20e642b2850b0a1a14ec95e87a50ee61174324899f944605a4475497b8f424af24bbc35325e125760c79406920b24144bd493b8d3a008a488c4e32d7d2436153838a8d5f0e6c1ce87ec896f13ec35784b692134ebc0b048ff86a25622477c5331c7e47d4081888f25a64e7a433c67510ce53c234acf750d29233625784ab2035229611d80928e1f010cadd46ab8ff620743f991db06ce148c35588cc8e171d3c3bf46a18e9a22ba34fd01b205212ac80f46998b861c1c2f846478b4a18140114003800628f22d7c0031469162600189f28b07000c49d40bd800602f22bec003133d15ee0018a408aeb000c679449580062742056c003015910a600189ea884f000c2bd40b1800602c205ac0030169053e001814e801f000c00743f9800625721dec0030d310b9e00186a0849f000c48641f180061a7a0e9c0030e1d064e001870a8323000c323418f800616ba062c0030b11030e00183bc8047000c173401f8006008a00ac25b037500361bf837d03e1000e001801f0322000c0c783950186064c38980c503f2003400a842721a6417c84d90dd010a100c1e490cd219e4f4402d9335266d064e0c88003031e0e540fc8428818b0644001818f072a030c0fc857d0aea1a02061d0df0006007e151801e8037052480240038036030c0c280030322063c0e98a4e8037000c00d8193031e1602061c0030036093c06183f9030603121fcc00300360d641fc40c38b0615d41ae80c31a1d093e001801b0326063c527921104be0d74062c0c5049e278424a89db12ed000e452817f1222000c47f836512121ff451d94b311dd229600188ff018a0612001c9110326063c0018a4f06aa0254130860f02fa39944524a3b868a063c11f801f14760e2430787f52d524a141ae88a4949f064c0c7935b00050b46235864501a20b44b2c48bba57e47948e345318c8a14c2018c0870061093e12788ba9493187c21d49dbaa5e276a521c3592779236e1bf88da922f121427384cc884f06440c78427122e35a251ec699146928de02184a0946b14d42c49404945b06c44bc4a25844600f410e42f985f20bcc19d4101856a040238bc6a30e2d288636382b70605286e286850b25863aec9314a038a4e106c27f44378d0e38ca047c08f086e4ac22aec55d080a4aea4fbc36514c25bf24f9c15b077a0cd24f3c4db13ab11ac4d249c78a5627166fb838c928b0deca9682350512079c4e389cb13aa0cd419d8355067a02b493289c510c625144f98b37162a297c59a852b13ee2614599846b071a5c9cac48847165e183c3ca869f13cd27de59b8b3906e614ac08696ff2686370459849f3928a0deca9682350512079c4e39265138a218c1b289f716422d744f9837b2a5a08d414481e7138e218c4c286cd16b20c0c3fe838d024659aa4fbc36506f654b411a828903ce271c4e589d5066a0cec19e80ad24ca271443189f7140614ac504812306061b3467a8b1e94130d945814a0386ca29a44c286cd14ce0c0c3fe89bd1d7d27de1b2837b2a5a08d414481e7138e272c0569265138a218c4fb8a5b14da3a144fdc7f32dd527de1bd952d046a0a240f389c7140614ac1b2837b2a5a08d41449265138a218c67a8b2293cf4d3c2998e832c0d25164f3837b2a5a08d414481e7138e272c4ea833506760cf40569265138a218c4a289f713f62c8c52d8a039d0a1fcc3bc49fb86ca1a3caab890f0fe656d453649f7964227ce5af954b2b9d25161b2837b2a5a) (q (ReplayFast.packedGroup 6 0xd44395888507360e7438d88288003064403a859514720c4400088c8801f1d743a34001832201d445e8a450a7a235c0ac85350e42121428e831109aa000436f9517024622cc4eb836516060d1451f40019166064403a859514720c4427289f911ae14d4a9380750322275c2ca8a39136204a418884e513f222f4522853d11ae121426a8397000215a41cc811b023a263446780c507761324a4786a900be01ac00789691e0a42947ce82730781233e008926d2031232626f8a26917b22f41cb9124917b1cc40c8807511ae05f43ad48b380ea06440be88d690270e741cd871d105116be1ae84568b2b064403a8a3f073a1c6c2ca8a1314061ddc3d488d7257e26c40be8b0913ae28044c645958b2a064403a88d7062213540be8d670172275c18e832106b6263440980d112c222cc52285af144e13744fc8475274122ce1b296eb1cde1fca409c0750322235c2ca8d6706b626340be89d706ca05e48f189fa88bb49f422e459580ea064446b859506ca064403a88131426235c08e898d06221354b758d5d0fe6289c8f191db257a25842d7881fa98629122d7c4850a6a056439086cb167614f46ee84c900da1474325864d0b5d204e03a8191147e187c0c88075147e149c46b811d131a10c6678961a8323064418884e309b62374467843111d6247c45e893911c910c60c888130622136c46784e311ba207c23188e51026187c218481f8e3a121418884d5073a0e6c46486870d462394459834b29761caa409c191138516de235881f102618e46ee896a832316dc18889870322294c26a84db145e27b424294370a7a265c19f899c832316dc0c849a988ea268e282843e832305f40c889e2930f0c442db893d89c6292a49cc523148116de49c85b70621207e1c6881f13c1146634785188b6f148c38d839d073620a43f988c70e36148c35788210f4205f44f484db257e273c4d1853d13b510c61cb839d073610c440d888d0b6e1cb249cc5230e360e741cd89392796152249cc5230e360e741cd83730fda225c3d089a90e6d245e3438d1a8f8711ac3b2d6f129850c4618887650c8211ac49e4765862224e403a817d13ae28fc3a8c7c3118d0c4649c876500ea1d4448b8311147d24f64df89c8862324e44c383110ea21d9448b852114a628740be89e300ea24f43ff89b8927b0d84aa496eb070e265c1a08d7f12790c4649c817d130e0c444f48547108a493c29e97051346276e34886391391261e3b2893913ba273c1b283110a42283405c8da113b6261a4eec17d1271245e4ee8075122e289a4eec91700ea291403a817d13ae0d141b28b0302521ffc4d847518eca01d44ee875113da245c513891f13ad27b6517891f13c51d464f68a2f06ca01d451f846b0a961d44422896b249e377431c89e093db01d44f68a2713e2048c59d49f186ca0d1458149ed8a460c422d7c3bd083e16ba4f0c399073611524eeca5300ea245c52249db88d6593cb7549c987320e6c2358454927323944e480751272235a4e4c07511ae270e29188e4937f207c2a549398e3620d248bc39b073a1c6c29187ed108e1fa241ac39d07364f323b2c12b0ec90c461ce839b0a8e20d4422831110510646235819090db148c49c8842906b0e741cd8021062e4f323b2c76507320e7425c9241109221b23b2c07511ae01d43b285949063070c177459582fa275a0b4d24f08b901d62ca80750306273c48b89e902d2270c26e89db106220d440a87a9257e268c4c283f313b9256e1ce839912b51656273859490270dbc3a84595830601d44f18813139205fc45e89e10b29204e0c18075137e01d40c1891713d214bc0b489c308ee27ac4f189dd0baa139440983f293c3060c03a816908d2270a4e8d4f113531134aad491780ea05a40c189c30a1f0e641cd84690a1d230e9a7852b2769208e1ce839910450e2699c85f080eb01d40b4838902fe230c1b28b2306860e1c4f887f5140a17568f38795269e17548fa4389872e11a41c489170ac645ac2728074922f01d4234838909ca0e5c8be43898abe15841c443f3872e0e642ed846907e523be29c891687130e5c8ba407582d201d44ff8a4b02fe237429583450e360e741cd83892a0501d60bf84f311de14b44f5807491df11dc477407582fe01d458a8a5280eb05fc0b489d100ea26a446149d182d226a450240758a5601d24d4c4690321267e9158609065906461cc839b032126062948cf480eb0d141cd839d0e3a01d24adc6af283d1d964ed87652dad24b623284548b2b0e5c1cd8594922b0d0c9c08d548ea303443a848ef91de2454472895b125a1c74529495b8a760d0c70a8a2f090a2672496c529068628f248aca1d11df28d40b488ef0c3e1c6c1a289ed07130d941ce8399073611a441387ed0ff620841c4865f08a923be1ce839b2a0522de47786871b021414307880b258520b6232947c90471abc41684b88ea71a1c396860f1b011d461cc839b24fe05e20c8c1912afd143ea6181918c82208a0c0c77308a905a623c8751032213c40b4852d0aca142c286853b030214ac293899e830322dc0b4819109e21d4429685650a7628cc095871b0ea60d9451d4169916e05a4094812b1352064427887510a5a15944e8895b13c21444287871b073a0e6c295835110521e4c6aa8a1b130e28349038d19125905a61b987310ea21c6caaf87530f4e) (ReplayFast.packedGroup 6 0x2c8e5918652930f083410390929173261c8154295852a22e2593c4e109c62fd21d4c3a904bd2c96301925285bb169416e4b23847238222fdd2bf17b9030611a80c1046a17ec0ee824f2be61a12269c53d0e76134a056c19f03ce02b258cc4e319a92c5695f8c6a962301949374b038dbe26421fbc72107ed2a7e2cf95aa94ab14049984a53a6fe4a3420a4a4f8842024a4f4d34913d11a4629e869094975c1463a4a45948a2a4a4f4c9e90ca5291654a8843150907de0fb84ca94830994513862c820304e408049f1844627c410d48738a7a21cc92d9646920b2414831909f03fe440251fd5bd04c908168a78f11040a42ba51ec23506aa526491e4a3b8ada3e3251bca37260128e61bb823506aa48f451386e70c5928de51a91a90cc646ba51ac65f0cd246aa3d9c15b0f6528cea2a8262945f06946f99210944f09942d3825e944720e444a44a583ce04ec2524a1d8a46148460042c9855a04341644a1b87e20f9478a4a17a8ca0b4c9314a1384e20e32506c13b02721a123a1c57b0e85281608b926293f71cec4fd4a038d4a51924ffc485099201b499449fb8dca15ea4fcc6df060927cea38889f29e927c62d185f093db478c58f46858d0a02bc00f49e984720992495c721046a24aa4f1d32b21792786068965093bb0994131804307511d26abc874893b704ec09c801e93af37cc12f48958c5618a401146858d0a007a36cc6e10db222524e7c05725cd2726a8983ad1c7a45824e1cc2f195a123465745e38bc617a401149bfa28a40ac0a58f1093734fbc24d49b18c121b92342c3a9272d122e2458684933b0eec207499784be098c2cf9452931b123c6234987828e3f924b5c47309e2103a4b4c343067e2a7a4b0c2b5003d1b0e361824e873712241cd495b8c8a0eaa341c2f50d06537a49ec571272524e632c8a7a831308bc0c449358ed220f2485c5230a924914a6948eb8f2a4762472c79f2579237623984f11b0121061b3836118f520e639192a080031dac00046bf8cf21afc2b5c84110710006000856a8d170004345418980020622002c00100091dae000876a8ebf00043af483d800220f241cc0011071214e00088528ed300043b4476380021d8a46bc1db10c6037c11148cf89ee27aa464c55f1e69230e2b1855f22f909468f3871b04a24b623b0c34506c60e0c3fa871b0c4208a4128876088b3106422c48bda48a5be23dfc7bf15b522ce1a59726906f149456e47538ea61caa41ac95318f11efe4218a9e84231efc1084823955e355460e481f83b615640638e209027048c35488c51791165627185230b291f062ee86768ef32314b6a89908edf21348fd96fc8e3f031c0cf426d8f421e8c3b387e304d91b3e32280d1257a49f41d546c5ac664afa357c47125e91aae44f82d68c9308d4afa88630c72031c1d5414385e603f40a145b78c9222722cac76f108515a614f86ab0d65050e03581428a1f11ac9ae42d1853e0b42064c051019203c63ca91e701e113fe1b7846b01a24bca1f9c365052e5a6495e40f180020d44295934f02ce35ec078802f27ed0f060db9461146d0e761578e8e8737045493141cf8d56073a188c6a9118904763d08897243e557c3548123118901d609194068003000408e852507820c4441a85470e360c5c42288472cd2478c3ca812300ea278c0958d55257e28bc4cb89b906af1b7c4624311823a0c4438d8357127a28bc1e0811d000214942db435789b60472188c11d09b600041cd839d023a1494413888f06220d5c34391f5145e1214357884709aa498c1f943118002047429286af108e0e6c1ce84ff0f3a0f040818311239a253427189ed14950fce68e8a1c878304741e080010a4a0e741cd8a530e360d4418884ff104e1abc41a81030f3a223c42384d502ce47d43968549012a48fc343860f08be47f451143238a7a0c7419187490c12160a03ac3810002057c03a8184878304740008525073a0e6ca9485aa87331a8ca3843978d46346a140c6cf0d8a008a08ec0750502275c000811d148a1de43f991db00ea047440f428180ea0474522871d00020e741cd8397142614a414084ff0f261ea495e8d551a3225844c6813112690e5e03a8397144e28fc03a811d148a1c74000839d073614ac27f87a911450e5e03a8533023a29141cb81032a4e143c4fc439780ea0474522871d147e0c46000839d0736230a140c075023a204c522411d80ea047451f420f86fa1b5c3a5414594aa4b6a08ec075023a275c5888000823b0004295871b00ea0e741cc839b023a28e448f874f144e20a441b87ed0f261dcc3d087811b0a4af404a89b112c257443669311028a26542868639126a115468c845f087e284a0c8c64506de0a0208ec0010a561c6c03a839d0736047451384df041e26c4414819112b61e4c09186a9118a35544c6420f80ea1c6c000852b023a289c26f86b512b50646000852b07360e7438d8829110a0d440c888230de61caa0c8c0010a561c6c1ce839907361c7a08ec0010a561c6c1ce839b297601d408e86870d1e26340008191269e040c68d89b10f02025437783510a561cb430783110f8221346bd893514265c4c91e8eb328e2065c4b0890b13f216b403b81c3041d0c4638d80010a560e6c1ce84fe832301d408e868700020d4429587990f3a2054448872d0c3e284ca3889f909ca0fca08ec0010a56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f408041578206055a581c2a32d1124be422884723c61e5495f8d551a322dba2ddcd551a322df2080c101125e16d448f85bb15d614846af8d211782211c09887951aaa31522ddc3770b76335c1978d21108a478c7428635a57e2ad22ddc37718d6478c73792bf065e08d47428b0283470a8c0d1456b8d52487a080c92f0b6a14842b58d1d020218d42dd47c185461f0231ac37715d62a0457392c10d22188c271846f1a4218e431a88450546478c40f8a6a820314842da81010b75348e23785728b772ad46d58ae682030d5457586911a4218e4422924f0756031c0cf8a3903ce1624061892b01f204022b5c92f0b6a34742b585bb0a4233cc27197051607357c5c445bb8a4216ec67984e30a8e211c3ca8d1917822df4390869106ae2c0c1a982af00d60a146bc82f899e7357c5de456b8b6a15ac29085bb026219266298dab184115ae098856b09c6314c2ddcdf71a4115ae1708521094e151c422884710962124927879510d61dc46aa8c5318aa264c20d84630c921a4459086390bba1154b2687010cde16ec2b5492f925e16d443c891f19e631ac8f192bf1a4656d40eb8a829a47075c5394cf3923e0ddc11a813119ae22cc5534cd79cde31ae4228d2094b704a41b58614925f16d46358cd7125e296c271872106ee148442d9705108e479ca69848d14e629c430f92c10d220abc1a9802528f5296e271846f19e524be4978355108e4894098852109c65c14497884723ce1234425886b108a478c1bb8a9908c60e4c40f861f0d22296c31c85dd0cdd335e6cf87210a420d5411a846b0a92211442391e3244a187c45992bf004a2a8c4bb8ab298d716d463584e319ae211442391e71a4633fc6c74d23a3ce12341aa92251a4531ae6358d9f90f2075c53f4d8f89c6148442d9705108a211c8f394d3150656d45394d23846a0ddc7378131154d335e237854a98d70d541bb8d21046a211442392251cde2ba25ffc19929c11f260948a0e84ab0d3c313871b1a3202843c98799267e1f9c3e48254978f13846354b679aaa2dd250ec6a5094117ee66b9251258231c22dac5fb0b6a28746cf8c0308d6247c5ff96f9108a211c8f191e716ce4afc5eb4b67923e2ffc1bc86df0d223004246850f178e2d9c1a98d231b1d367e50984fd08d619145034d99900e20f250ecd83143a34ba6bfd6f92a2221126b1cbc71aaa2a3258acb150a8d17ee23785fa9a3f138c53f4b6da48e34822fdc5fb0b6a347c2908549108e479c42291e316da05f495f8d9917bd2db62da891f23ce0dd40be8b6d1ac614846978d9f182d2db61ba831f06aa3a145b64d63855e3a1460b8b6d11d62a5a2fdcd1f0a42152442291e31afe17ec26a85210a9221146b1853d0d221b7c6d3c6391b47493c8f1841b08aa0ebc26484cf08fa048c414831702ed358e2718d629aff347c2908549108e479c42291e30b6a35fc0be8d9b8a42366c95f8d9999fe2a1a6bfc5b51a3e36642908549108e479c6d1817d0dbe1a442da8d731afe363a6d1c6df118a05f46b94d998a821d540be812d1b3117ee27185fa9b3314842a4884723ce367c6cc8a949b3f33fc4598a84962b138458a4d9da6565a826cdd70517bd36664d28bce9ad7152c42387951ad5365e035813c9b234e142644d5981be0bc66ac82f11f2e09d47c84d8f86f22c0ca038d8d8b9a38ba0dac6a5023e06d26bfc35306f2348c09d8b03055e078c329860b277a35e60ae968d013d35ce2908a45134a33fc5e74d6b934a34645b04d69823e007a0fbc1f709912db65b68d5f152d358e2908549108a476c6b186cf29e230526b1c6451a5e30526acd0fd218209cc7da4d4b99b2342466b4a3586820d145d549a98a6626a200ac5a7002926de29289b6939f19ac51a42c986920b22167c2cf139d25de1ba89769a7b0d049cd42f385e658a269bc23510c50e861bd83a088530dec2144a2b86a228aa487c343121d15d63018574833b0cac0ce442786b2109a684c5231c1527b64f692bc97a7138c1b2843c91a30d141a18ad48d7f138c01046258686227230dc5250686008230ac10d268516d623584a70c362f4c69b8a1d1a7a0d942a48845108e21448f191e70eee4afcb758d4b2d7259742da88d10dde50dc5e78943178e586c8a086150c4a1afa468c61b17a634dc50e8d3d1a960d942a488510eee5bac68488d1179d34262a488510eee0d946a188d1182634245b54d538c3e586a6a5ca1d0a9221443bb88c7182d34f650e854910a21ddc43d88c7152934de5e9861b17ca2fbc68ec5211a5d2f4e168861b1a3a14846c18c9a92a70404058461b8c360d945e98a1d0a92211442891e30eee05dc09189532dd634dc4638bdf1a5a2f3a69bc8c70a821ffc5ef4bd385a2186a211c2370472108a30dd6630c362f942a4884523c64afc5e992c117da15043ae972711660c2c5e28177024634b2695d6630a9221148f18d25108e479c95f8d2998c2534c5c04d25a57e3162360c7850145186eb318d1c8c2702546d0456b8cf2186c309856b0d81348e0d2929d03c62c8a68fc5211a3b09c42a44d0f97322b144d98c9a9a130d0467a4cf986b223aa67ac4e32ded2446152891099e7152c1a89611108d221e1a0888699e3187c5e04c478cb2336260ed5390be52d2e274932891d7479c4754b418b8a132259cd0df215e0804788420b841641b2475d49311d5) (q (ReplayFast.packedGroup 6 0x34760808b1919ee14846f38c4b06ca34726a2c5211bce35126a5c0f30a8d351605b83651a3a36846254d23816e0694908853f046e0fe403d81e12979347666b96ea9a1b0cbc19082d899ef2c64290801699af1fec40e8d20985730acaf58caa98eb04ac0aa4c438d76531a5d4c8c5132205b4035930329192c7e0f488a6963304041b88d1d02fa328c2908e2306165c9c65749a589b65772488c57318b5204e95f8bd886e315041b88813030905be0d28a2f02de0b6a409c5210202204c4888e2306165c9c57549118a42204c26d8547108e479c67f87951aaa3464488852104b5219614e85dd21a2434c2ae90d490272b7c690884723ce33fc6724371820215040c283710a42136c2a38847108a493c8ed846f13490dc6290881308de34841b88847151e479c432893915b9204e43088131a4256d442248138a4211bc6908371108a211c8f18795255a557c6aa8812934b1c7420d8641243e115425887ec9223315460b8131178121862908d2318f221e455747419792269454745fba7720c122dac07d01d9129653f8d0d15cd109e55a890b14e50ce61b98e2285cf2a4c56d825b86de388a0e9c795131a33e4670411983a60ce421341018bf6310c2da81011bba121429a84eb03e2126a080c9110b6a310c2fd825b020204642528bad06820b9a252c1011886096c2fd8911094a50dc3a044a58202310c12d85b5122217ec08c8365070e1fcc8f18d3d1b9104661b2811919b221845d6411982322c7c58c95ce85cf0d946d68c7482331b4c1bd815906b610a41578ded27da1294438802302720b9ca1f8119003e0b5c11d82ce963f31044a98b1e922316d462185fb122237743258956922316d4621825b020224425bac129096d244611a80b706ba09943078cf706ca35846398911067e22ec62082a724222d32488cc732bf633623a0c341067e2dd22fdc10104b61d042fd85b50a82352c6a28cd7146a2ea448882c718e1352e1b38d4b068a34246d68c709a9733546e38c72922311ac4884d2586ca352a3a0c25b188604046928a3508d604043a0825a9a4b16d467bc15910a2015c9038d8e9633254c3f9474199ee2c6212dc5b5020217ec3a08c4304b634948f188452cc60e3212dcdcb02b2096a3a0c5fb0202325c3a08b8f135e32623a0cc43016e0d742fd8101192e138c3a08c5902520dacb82851f2a62283a3a0c5fb020216d42a087ff1a52598c3a08c9a9a2f598cb828c58936f50d468b4021868614941b289b700412ea65d48bab17060d846844dcb9932143c5c74dc3a3ce19626a5c46b19e9351664d83651a95310e9e285fb820217ec61f817d123e2b5cb42838d108a211c8f18795257e123c63a8c4306a60abc5788cd8987f05f4b428d2e935f216c92286588bf705f42358dcb020216d4b428549108a211c8f192bf0bf62ab463888bf18360d4c4d78b830a1e31ca4d7d22518e517ee8f387950bf630fc09889af14f2143c56a49afad0a04c409683530f2a15043aa8dc30d220d5cb6f89af0276025404f93bc987f479cb428c3f153a210c56a4c3fa3ce22fc620884d1a8a2dd22fdd6850bf630fc32c81311751372e235810102fa35fc3188ad29b934afc5c14dc59836123c5564c3f95a6355461f4b6796ce29e26e1d1e7175629e45d4848d0f062dd258cc5490a96148c58c4d5f9b86242c6af8ab49b875c945c44cf3921633cc5734dc1953633fc6164dbf98c222cc60c4db9a93e2e026d8c1ab044936be3ca85aa9b3f020c0764d0b8c721a4266bc75d29f2192c4ab81849387076ca8283010246342c4d3497386f64bc24abc35d016e486c31688fb86ba08d405b8a2690a308d42c0425b83a6363a08dc37b02b20d7411a80b70b02486c6948d9f04b5045608d81150d83034c06a801e820334844ab8cd70a4216d4422884710a2478c8f38777257e11bc08083652396354c33996592dd624345c48125024e21148f192bf08de211c40c815f06ba08d405b921b0c1e25cc90888fb0d8125ce4b986c08203255c23781011a56270c66b8957020216d41ae8235016e486c513884523c64afc8ed862d0c063774a618c629387335c4ab884523c64afc4288777108e479c29089c31aa619cc6d78b888d8314840658d5b295600cc3af86c09b5f211c8f3884523c64afc2908d5310a21ddc2da8235016e0d94b758649121a48445954bbf81aa077414649c38202255c66b85211385255e690895706ca335c2da884510a2478c3bb91cb02f25bac09180c71a522efc369950527da5bf44868aee977f16d466b895702022efa6d4c1db272a218a5dfc365108a478c0bc80c71a52211c8f385210a821d749608953177d369e0ed80832ba9367e677896181a603544b0495799ae04042da89571a3a348442286d30a4213aca1b846b1b1e35e4657853d1b4e37726c7c35d046a02dc67785812436289ca4b862d0c0657d26bcc90b11662dc24abccd7020216d42a0875d2582348442391e71a3a255a5dfcbbf0d7e34241a08bc0977f33b4a698bbe9a530dec0ac835d046a02dc7278839144e09724e1c845108e35e48f191e71b424afc05b8d2892af0dec0ac8caf1386534c5cc823512ae0b3c2c0495386f614d48f191db1cde23d4190823b03ce03144a981709af3211442391e323ce4afc6308c5f1086306266bc101278931ae4638ab4936f0d0c4db95568203) (ReplayFast.packedGroup 6 0x5b5c64b40f3ad0a04040b780ad01e6293442391e7039e0c9456a865904b629e40988a8c864b0abc1a98a4d108e1e5442291e3015a05bc0808af10256388c12d830b18020594098846f02062eac5a6948d054605b480241cfad0a04040b780ad01e6293442391e70f2a388c12d830b1ac6073c6aa81671882025432c872d14c22d9a0e7c0ad02de2b54213865915a631ec53c40f3ad0a332c56789c518760d4c1578af1108e216c2a38cc909aa1d3c3668716815b073c0b78101199a02b464d84db19b203cc3f440ad820205bc0e78ccd015a136c66c8523149502b6080816f039e333466c8523149a211c8f38c47175a0d542918a4d108e479c42291e309b604ac479825b04ae0c2c60180c70e5a183c9128325015a2b5a2b4c4db06da1aec2dd84fb0e69073e0b78101039e148c25f8cca839f0ce40b7810119960dcc61f8c93068a15a40e794b31b5a2fec1538ba518da57dc5a346138f261e543ce91db108e2244a7895a90a9117361b586b5128d16ee6a6812f188514860be8c92894b08ec00f442795aa21b454e43f98642218a1b8c33f07050c5e086944084e30d549e741d787f205c20b7ccd7020205bc0eb85211bce1484690884723ce354c3398bb283af0c5c0eb816f06e204042908de7016e0d742908d21108a211c8f191e704e2109c4ab921b0c96183cb0d88350e420df43668d2901aa1292213cd531811075e0b78101084e14846f383410a42075c258c3650d7d075e0eb8ce0884f109c0b781012dc614846a58bb317a62ec2213c42702de14846f344a5a556140411a835d016e2144069817100861ecc00f4427862e05bc1b881010a42335c1ae815907021c842a0875d084e129411a89571256192c6ab86832de9109e359842719c1129660483651a12301a213c4e313c10c5e0b7838127890b9eabc86530b9a26420e9cd85170105be17381d302de4f14080842709b614842a388471032129418b830b1c45129631186131ab50c5eb938b9685cf074c0b7831702fa0b9a237c379103e5642173c37106f20b9c231c74f1cc10b9e29084db0a8e21148f18e231b0a0c2c173846f08c6357a237c52109b6151c425886b108e1e5442291e306f204b440f846f1a32118c311890b19e61f04535446f8a42388c18584db0a8e21243b888470f2a5c9c5408bbd15fa05942ee8103122e1c02173c5211c460c2c12d84db0a8e211c3ca82e72e4e34645b5431782de04040be8d21108e1e548f383171a32534c56e431794f621e45d941d388de05bc0e9817d0c66148426d854710921e3c425886b108e479c40c8845249e478c1b8873102021504235841b1af2388c095953b2e0a34ac5cb89df062e033c0658623279a52ac6ad847f090200cc3b4875f10ea1dec25286ef0d9a455435e84b10c7a1152252c6230eba30ac8dc87c109f205541e4941488df04040b781d302fa109e5c881d71941074e2a0818502de04041b881d30a42388c18584db0a8e211418b9705249e109c20d84631052357c3a786cd262218e422a84b122bd109e080837103a61484711830b0c66136c2a3884b10d6211c3ca884523c60de4237842708c616ec25297271502188c3e08a6b103e455a2ddc52110f216ea0e9c5211a42211c3ca91e703a633fc49c44278a42151c49784632e0a109a237c52109b6151c42391e708c6096c6b58a4483a716ec56e416f83a6350c0b781d3278a05f42374741a6723072237c1310e82040443041d382de04040e9846f0a42136cb828dbe88df1484231891083a705bc0e9817d08de148426d8547108e1e5442291e31c465c14a9d830b018e28e404a81672e4e2ad2237c10102fa14846908845108e478c3ca92bf1045074e0be816f0a4204040e984db0a8e21243c7846e8e83148426d8547108e479c42291e304b6366a237c4db04b65c144d28a87021a2f0a0e9cd21108a478c95e881282df0dc439085410e8205bc0988cfd240d05be3a08d43278a05f43a0816f06e231ec29084db0a8e21243b888471c46096c18581d305cf5c9c54a41d38f2a0abc1ac88eb02ca304c0818d1b05aa1a1c0d294eb161d05be3a0837118f605f40968d210a42040442391e70f7e074c27196930202211c0e984e306e20df409194070d5205ba0e9c1d315b505be42391e70f7e21243b88795055e0d6429082e711d6074c37e846f10ca1a1c0b78b5485cf148417386fd08de21943438d5114c91efe5478cff18111d063a08d8f02021efc420852109b6151c42391e70f2a33da420c52116da26323dfc74106e204043df83710a42136c2a3884523c608d41aa837d2a76031c1448a3903ce030c2c482b512551efe1aa8e530a423484423879523ce210423187bf163222fc62447bf86aa394c3df8adc8e8304043a0817d1a3a1484459825b178922ce290825b11662fb26a2c103134934765f3827184e234823a0c37102021d0267bcdc1091e57ac56147418a421d0468e8c7b19ed347626d854710921e3c12d89a5178a04345444cf788c6148426d854704b6211c8f38d728e831d046904c7b86aa394a3a0c521108a211c8f18795131a0d5472984631082138c95e87409633148443c87be931b2af46aa8c269083263456d437186e233dc58c8521020234746a28de7176a0d044208dad18f534761b88cf7163214840808d451a3a379c2908bb506820d9435f8b0919c5))) (q (ReplayFast.packedGroup 6 0x1e0c60945fd8a8217f43aa812d02fa138c30585252e0a34bc5f0460b950e371c54b45fd81e6138c0be83530e4217f4291885b2e0a211c30580bb066a259c475898318562a3a4c1c85b10921e3c42391e70a46388c185872b0d0e351468d49678176479c3ca817d150e4d3c8fa954d1207040c34389028c17216c42384e30a465c141a98c1d055e31022fec0f302fa138c2128a950a4a5c142a38bdf108a211c8f187950bfa08fc05d83350a4a259c390860b0d223024711953b0616033c065816502ce20f6082810b0ebe4fd22fec4e301e605f42a08a950a4a151c4248771108e1e54422882b23c65c145ef8b6b069a5b7c0b28095013a025c08181051a361a1c1578353287e4f244b38379148a3024095953b018e033c3b485fd1322501c92e806b02da5234604825313361fb45fb84f9130517f63548193097a12ec37c85fd076611fc2ecc5d91079291639083570d2204ec3058a452aba1102620caf1135e29ba35dc12b09c61aea61fd519257d30ae3058690983b2f7c4d78b628acf159c68a4c0781e6362c9e2457989c6136c603427f8af2566a0e8c1d104fd306e1ca93d326fd300e0758440980304bc35a84ba97af06b4b43460b85ce182c4bb4971a3ce1e541a88781269e25c43964bd58ca6172c2644bd38cb229ba5decbbd08ea136c2708bf0977b135426d88b718112ec62928dae975711d445b4b8389c232da5c0c237272d2db627084db198a0e646724b678a4614945524b19a3ce1d4a587c1031b9d2c26351944e8fc30e645ea426f8a6628aa136c12904da05cc139826f0fc11c5638a9236944b076c1bd86cd2ce258c4a8295010602093c06980d501fa17ac512801e95fb08fc88894db2b292b4e29e84eb1bba1b2c32689ff000524562958914953b0dbca4d4245855a0d1c3fa82450fb65352546c3370515091638d87f30fea1f9c8f38244888b4c3c2224a4ba0e6536c2204a45a69215b491b47c786961c6c3e34a3989ea28be51792c2946b0d9494d87f30fea478c0bc80c902ed28be20e844129ce26a20bdc64501a209fc0bd81c1296d28366778a0d167501460bb817901960144078425184a21fd2505ca0b143728bc50d8812945f0f7c1f583ed1e3101960329299074d282eb728f2893c301b409f46b780121ada3d4c08100fa007a28dc7a90a36336a4e2d547191526de19482390b0510b62168be9053a2cca0c6c29d03192636003812092b7360c654493981a65492147c31f051d24de0a0902a925f02d4220416f821a05bc0a8491788ea41ca488c2af2d3617cc17d85c31321242e24283f6904b304464081c316b505be0e7816f0f15208608692bf0d8a20bc3d086f30fb60b2240cc4fb09711fb623a8d9e8fa708f491847a989ba137c65d4445a9b61112107d361041d19ee06885f68b3355241c1430f8bb611a433b430986f636a2118d355061108be19782b304b9071e0cc8b28838b190c14f911481eb0a7432284650836187c293871b06de0eaca348821104a0c3c11782311032479c3f687a90fa62854a55872f02f609fc01985990cf603d40e281c7126922fe4ad92792bd522ce068895a913f0df494e94071b1a1d2a345c63d0c761a2a355c1b30d5650fa216c2a7053e2c320c6c5dd0859062e0c5818d0fcd21e6320801c905b106c320882c90eb190c00e48658282405a430c37b03b6063cafc4841abfe231a41ac351141514fe0d29211145e227c29f47bf8f7e0efa411d25d05190286294862301423464a318a14903f064c3a546718a525aaa216c671085a344a195c589000e08d419585891a6a5282409d16d23420f9c79547bf93761efa3eacefd092e1f523dfc5cb26560a3235ec4170b8a103a35bc00701ad096612c853e85bb28cc19782dc8d431a3c487461b82461b7c47745cd82b20d7449545878e9a541a258c6cb0d41115e09188ee86c30bdc35b43178256073e18b8d5482df13ec8fc40f38a4203cc0b78101039e0d841ad84b109b6345c1b285872e0a36b449b851f146a040c22b45878b0e31ca258cccb18da324c213c365068a36b21b0c3612d0a073c079816f149a21148f184db2dae345a1b0d685039e03cc0b78101199631b44db8c92839f073c2908e690159073e079816f02020d8421384b1025e136c0e784fb0a46173466a44b198e6148c0e74427999631b466485231b550d860be816f01e65a1435e810106c2073e526884523c6136c21381cf1a2e0d14258436198da2b3c6648c9309c60d8430d46bdad0a04040b780f30d7a136cb829685149a211c8f3879518e62ab4638954d04b61e043078bd7012a48f44d78b828d7b31b46d58cc88d77173427d97048a431aec079810102de148426d86bd02fa357468b46bd983639ac6204521999631b461d834b0252282429046bb81e605bc08096850d76136c52688470f2a5c146e246bb999631b45678a5b18750c96291961a81e70c940798b090d7605bc08086bd09b61efc6e585bb2dad1efe1928d4301e51af66658c9317a633222ddd1e3108a00d2192c0f302de04040be87bf0d7a04040b780f30f7e05f4526884523c6109c526884723ce21148f180f302de5b5c1928d8f0b751efe0be8ccb192630ec35fc52306ca50d4b7546bd8a46598c6ae8c408d7705f407945bb8cb22e3a1dac3b3076a24d2079c0f32789109eb6b8c98864b5b5c12d8be4839f) (q (ReplayFast.packedGroup 6 0x6b410e82af06ee0d4c0da81db07424d042ac8bd706c208be06a87ac836b0abc1bb835301565abc5d4873b0dae1b74a6580b5013e007c0da885c843b15043aa41ad855e0d4c05587550d220d5c36d864b1276276a046c5411b16061415e810106ee0d4c05581ad09aa0234b4181410eaa11d495387a9145e103c20b80db24ba0a24146832f2d362ef2046c407090a1d54501821d011a15e2055c23b01a6107c055809283d7035411741ad9b160af40808541030a0ddc1658141254e1d540f58499177a06d40d681dd050e304a24cc939177e02d400f811f00fe5a3a1fbc0d50fa907ae2a08d8b059607ac2b686a507ee13e42fc84a1020625c489e80e501d624121fbc1eb0d4a15b416582bd020215046c5818506a60ddc0a092a708ea12641fb859f2a72110408180950c6a13ec2918525106e2ad44198ae68c6b151c422884723c61e540b184a52e0a143c53944a595ba361455a449981be01f425243f788ea15046c58185057a04041bb835308222dac92e937712e203b4144810317a107ae2a08d8b030a0af4080835306ee0b2c0a08755254e2ef449c83f709f217e424c8deb109e2f0c4ba81eb12f1126615e81010a82362c0c283770d0e126489e80df01ca03ac542844089332db43fe8547108a211c8f191e723ea2d546c28b2a87ef24e423a87a9093210441fb925d178637aa24cc5f3267615dc3178a5487ef105c208849924ba2f0c14582d5285208f4a3f8440859715046c58185057a04041bb83530a66101c24287550db60b2c2bc808d0ae206d45eb81ad179e0cc40ee896d083e0fda046c6db011a17c22bcc6db06ee0d4c6038c7101be01ec072819d137a25b400f894b179d023636d837708ea51c427494f50d3a28bc4d88117049e0cdc04642cb857a04042a08d8b030a0d4c3aa86db0a660874352947124aa17e4081897112e649d45a282cb006a211442391e30af2148c29286348af31e542bc89e515e22c4a4f2d705171115e6b619705156a15e4555497392e603949bf497196da1ff496e879512e25c3a10ec6db182e4be44f241ad835a087410d85a101be28325d4c2af06a62ea266ac16d291931c61a9837f180e35d411181dd033a31c41598979049e24e2638c6db06fe217419d86d5050a155a482d2751209305e1bf873b0daa305a36dc64d0db6155a623c2af06ee0d4c4c888c503d2079c09c885d016a027a327d1c90c9d310e770820d20412796127855692e74dfc1ca80eb13c91f56a39828d03d60cda37dc2af12e6015c16b407180f607740384497ab32211a1d2cefd0faa125c1d286fa9827304c00f4c41a34e4104256918e98574a1c9bb4c1d8a0652ba60bc3371b99261e07289e48417082c4c38ee8841744341058f00982702d44de4c0780fe36c25f0c28d0512170419b48b991723c425efd69b1bd52836494821914191296a2684a5065e55925eed0ff2a6a3e6a5eac03d28491296252944c97a740e425a918497a30cbca144bcf865e2f5c19b4963817e258a5e6d2f900452f261a6852502c92f162f385ed00452a2e92e8a8b051924eeab281b512752ef6127848717792f0e19782b3049e0a2a5ded2392da6093a5b6ca6b0a1e295a482d13d13ca24125b5d37f249210425b1d54321852d8627494f51362045c00f4b2786a65642545c289245648a42e58336950b1b9ca734a45846a0d64ab04a0d9be60a224dec23b272d26c62429558935f04dc824410182020e644cdc4db0bf9260e6a1818492cf0d6c6b349438fe6243239ac471191d0c46b34812319ca5c1439a831118f104061cc8c07020205f441b8a1291d71494509485f95d62a0c4898acc8203301c1cc885f09fe0402309c61302c904062fe8d7d020253cc43ac4e316da33b242fc10102fa217c05d8335020214f41b784850a6626c447584d501a221d2475c4850a7a280c2bd8bd50aad21d62dd817890bf040448f836f090a14cc42f887501a2148c0bc95150f42135441a8d1e90eb217c068836f02f2370c3d0485f942614944d08a8083ef496c0fb48378a4620da42dc64310bd20f6310834f10e903d606880f48fc354e42f845fd8b764af22bcc5230cb211c4a424521817603b21ccc5210af20e642fe8bc909b62f3c2918a4d06725c144238bd11786479c32c8c7b16c117f629083990af2247c5e88591179d14861cc8bcd09c614842128579128617f45e4812b179e148c42d89af04ae211c3ca817d150a4d3c3c080cf019620f22fec399179a14842bc8bcf10b6211c3ca91e702fa2a149a791f502061a1c29992548af30e645e283650af22f247118523179d15e61cc8579178a17f45e88bcf0c17148c00b45fd873214840108a8506ca2f3c2918345296626f46d68b6102f22f0c0638a0c8af30e645e28365179a34245e743998af2301c0798e6902fa17f426d8399177a2a3a1ccc4e101e605f430583531306259c1cc88eb0f42047495f87e092cf1384079835312ce1f84157811d23ce2bc45e94983952e27cc5fc496789c24afc3d086a30a6628aca388a8a8bfb182c29185470bfa211c422835306ea0abc3c18e85152d17f62918547108e5c141a985fd11d62a1a305cc170c622a522fec5232e0a151c2fe8b632446211a1ccc399151517f654a8e6b150d15e660385fd01e605f4549860b164e15e44f98c128c1705f4549852506a65c142a38bdd108e) (ReplayFast.packedGroup 6 0x2ec11a835504ca183c1cb8523069656121cbc86d01e605f401488bd017604d419a835506f21c8411a833b055611ac55a8ae72df25734422413586f2266c3268b1e805302340be8029123e04d45b383f9088a29341cb88471b8629c2222c08d0a1e2dda1cbc0f3026a05f404683f906a22d9c1cb8a4c87f303cc436813502fa02345b38029123e1d3c5528b7d08d631241a6894d0256136c4238553092e1e54610810302ce4c44366809503e21c54aa94135805204d4291834b138e0e342918029123e03cc0be886d108a211c8f191e70cb21cac34392bf0a6629cc8eb8e5f2ba2079c981850b094504d648f874f02fa21b445e844515b900a62358029011a05f45b3813508de5be442391e70cb20fe4538446f811a143c5bd43f986a203ccb7c8397908e1e548f3878102ca1cb439582cb812a240a09ac0f3005202340be8b67154a314c5be834d09c65be424b9705108e212c0818c210f2a21ac09a8c490d2253d431c8c370bb60e5c357413582fa2a945b396f9108e1e54b6f809710921dc4425886b108a478c271886d2e0a30841a68497020a042c4c9953b026a031c3af886f05962c841fc846e8597138c3e085dd0c3a593438086790d2d00a6235817d0052148c2a48df7091900a6014853d10da05f41bc88bd15022b9c27196f9108a212c42491e310d61dc495f8ab50dbe1aec4e18b6c805305f401488370a92211c3ca848f15b62b72014c86d02fa151419084db13ce152c422884b109212348f1886b0f1e1dc44708a8115ce0b2c095953b018e032c0678a8502a2218c014810716da1dac33ac2a329d6177434586748a8b21b4079808d02fa136c4f3854b108a21248f1878f091a0b2c2378a8516da01dc2a2448d891a4d7453f45458a8a2b2cb1389168d77177435d499b846a0d5491e8335144521b6080886d073205f45b38a1290db05f4436899b141a2a4c48f84ff151d2a4e506899b02fa2a4a56dc59515b52a4e291846b091a284c5494a0d938e266e436817d117a2b7454a817d123e2b9c27185fc917b2ec4247486d917a148c526817d13ce22f4291886d0e9e136c42391e70cb2096c537970504e22a1a436c8bd02fa21b245ec9e702fa266c54a44598c8a1162246c8bd091921b629189e710da2832517c475145d2a1626d8c7494a7171c1824a458832281a417c6c518c1129606f8f8a88cf18e44bf4445857a03cc2998467246631ec512850d15022db42228b0288cf04ac26d84a7156a1294417836b0d8a1e8c08186a924821c2c23381f11b262b2a304c4890c1122ce18f96dc903322cc93e8a9c8a8b2a04552819914d5119e23383b11032151251ac8a109ea10741de8504943711d458d4a0d84b62a4a502c9e7067235745624583a9f2192c2c149e594262fba4e8c73b099919f61538b4289670a7c51a44838bf246b2228c451019e032c414876b096619f424149bd89fa281a4d8c52315ea0e324c1c37f17850d5e2d1835692eb137c600497383f2306a4b8c37b29fd24461a989108d075d24341407181aa01c24a5c039180524ee26a8a1a90c315c443049058166291247ac3991795040615e8100815f02bc5c0487586ba14d40b840c1850e030242fc1f914a51a0e1978682909f1a5483940e181c24a020eac1d51eae09347a641d5a11e07548814497892e151a419c34703325352416d5b511091ff63108cd88fdf1e4c3ca87ef2d9d0c6e156831b1b091fbe8f191db13a11f860918a088fab26845f64135819e04d412b47ad94260e623c1cd2f185d1c6615282a715dd1aee15186751d5e1bfa31ad03f234a12b48c64613a26e092c8684255845209522dac659194115e66dc8b988ad34ce43f044998326501a1b6c36d105911c66508cab0d763182231ccf1175910a62f1871883a7074c5c8439789b219ba1b0d21f2abe23d43548d9c86af08545f041eb8e420dfc7228359017607ac19a892a83d70d6411a80bb015629141328a2703d6007a046c541057a040404683118262260a165cae7156a1aec56e421d8f522672046c0f31b1615040c282bd0202023410e837708c508761a9808d043a0b2c1888bb517822a0c26d894d0a465c14423878317150c4635183730622148c19c8a7b0852040c1cb8d93170a1fbc5ce431197662a042928e228597087404683110a1e2bac67288750a4a2934b828847190a1e5416583968623087404682bd02020c44ae9811d072e2ea43ca91e702061aa432c8bc9263604ac56e431186e60af408083770622148c32c8913069e188471188850a860b9426a8aaf17563192188c3110a4a20dc2b48ab486231a8c1b982bd02020ddc711831115ba31e4270834d05ca32dc3c98d930597040c5e4421d811a0d5c10e8bc11506148c351853328e2121427588352d924b7210ec2bd020202341a98361055e0874ae982ca86c3023435194711612040c1b08523085229cc3f78a768853148c1a8861286c32a045c48ba10a4a1fba1abc08d1bda0af4080835706c21a8ca388b0910be040c2928bc90f261e548f1884716290d5e0468ded057a04041ab836188521b4c10e80230e4a311a1abc08d0d4651c42878d2f0a4a5ad455a84e108e230fa165c6a31bd5087636982af06a65a6c275929e811b023407941b589122812046c2bd020202342a08d8b164e06120d6c4750b6902366c58541080e0af40808185011a)))) (q (q (ReplayFast.packedGroup 6 0xe34192846b0a1e005cac48a7706722ae2192c34b0a460c94079438d8a4603cc01a800f064a2b3219cc60f02010c961c684751632211a171c0f3006a003c57584db09c6138456e8ae7159614cca38847505c628d41de80bb23922a043078a1b06e6125c5b642e387725bba056c7c3015a275401a800f156e16ec95f4157a3b6478c38e83732ab6557ca78921f03161142080c0bb247902b63e189d501e600d4168800f15d614cc291834b015a2b7c2ca854715d2211442388490da6478c8f3878f08621cac536868728e250140ab8acc815b0d2c291800f006a03cc1688a4d108e479c39686590c1e2a0c05d923d140900d600780ad011a00d417184db09c20404192843d0a460d9c21494b3067110f66248257186d10a6168800f015a023401a810105c6136c2708325017202ac29b85af022a03140d6860b186d0ce65bb825716e50c96625825718710b8e08082e31a7a0c941718101006a02343058b7c864b0b8c00780ad01720b4405580350a6e02342d78851091a33bc2388115018a525c30781dd064a0a34291863923ba3082171c10106ca0b8a192c101006a02342a3884723ce0c94b828c2085c7040401a808d001e10f462a410182fa00d4046800f015a0b8c0be8035011a30b429182d10a8e211c8f381010cb22dc2080c17d001e02b429b848d02010b8e26d84e1184e095c611403585c60cfcaab87f323b655fc171833f2aae1fec40e83652ca6031c5048123058e357400780ad05a20ce42148257088a2f1c01a444589d6095c1bd86d326464cac1184429801e0e342918ce48673003c05682e3067e555c3fd881d1aba0ce412b96c500690ce60078e7119c50b8e0be84450696165400780ad08de0b8c27080b90672096c2878b8c8673003c05680b905a211c4307846b2b110b8e2228595069611bc291800f015a0b442a38543108a211c30791db23ce1cac34380b908d60ce4171847126ba15e2171c537091a0b8c2da8b90867311142918339085111be00780ad05a202e423785430c1e18845ca847186ba486a222c44508522dd46304445888a10a400780ad0a6e0b4424780b9091a096c647873508e1125e1518cfa891f003c0568cab1942095c39a8d7e88df003c05684e309c2562c12b8c8c888b1114214c17d0852003c2378c6308d6148c2b9446f801e10a4056853705a202e42468b990b2a244c656825b192110c61bd89c28853003c0be8cae873313d421442d18862164421882d1073211bc29287ef091d11be23782d1152911be1688431073203cc222846f04ae125c19f8a010ff6227440e800f12821d6224bc0f302fa1114237825717c611ac238c4e10ec911be0be8399001e2f9c19f880d1139111623588ca88630b440078399086222f454b443185a2003c1cc80f302fa2fbc6ae8a0118161fec40e825708d61fc45fc43f98c2e1e4a168c4ff11d6360c168800f15d50b466c1817d05a20fe212bc0b908ea095a1fcc00f0c8a279423589bc82035c1460c402993b61332007c08d001e00a41fc89b100422a92014c00f0052040407980c1262a0fe41b282c7123a11ac67a843108de395c28792f3088a1c645b780c70d9658c2237c00f01e6000c624443188de314a1fcc00f00520404616852301e611ac287838d16e2211c05d879523ce030454d88ff23ea240c9a7439b824e033c0ba41018202003c16883988203003c0148101185a148c3d64397951e0fcc53d4135a52e13ac20e8de126ad003e007813483a72594259400f83a61afc00740c186fe14dc05c835d0b5e33bc428823524360454a4b828901825312007c0f30172074c19f800f00060e5c1b282c72aae594c168846b18f21fec06383f9103a34a42a5825b17050e5e6ae81d282d705ac19d41d3801e03cc0e980038d9614f40ac8721090a4a5c27584c9083a107c4ff8003018a172cb3e8d6684b711d451c41d3872e00a41cd81d30a1e2e420e9c0290696148c5268845108e21248f191e70f1e1cac343825b0cb2003c01481d3144a2bcc4d28a85020601dc6c98b8c84b7148c526884723ce196412d8b6487370e5c1a580f3017200a41ae839b09fe11ac5f388932b110e6e29180f3149a21243c785371a8a16ba1cbc00f01e602e415e80291942136c2fe846b17da152c422884923c61e3cb3d953b144a031c59b8d29172e2a140cc8077149611d464742579142107c1cd400f872e003c1a5813504ae11c41b280f301720d2c291838708621fec307881d0a92117c22044718a4603cc01485410ffe317c95f81292e0a1e842a984d523ce117c3a94257872e003c1a5813504ae2bd429180f30fd2152426a845f2aae2c643fa42578a4600a464f958b0256096cb82825717d6317c0638d290a1e2e521cbc595001f00a40078cab067e15046ae82c7072e33821cdd4f509d20e6c3d4899d0189003e238800e891b16bc08a8d2888e30cfc69243f99aba3022007c4e307f214f401485410bfa2fb41bf87ff105e1aa400743f9805232844ef84e3026a03cc23883f908d65204422884b1092478c435878f0ee254ec4d280c70196033c0818107021e34a43b58d67172e19d41908863166d0fe6014812b09c604d40798bed06de283c0818dcf0faa2e5a1cbc7ff190504d69e2802990da03cc0be802906aa02ec0f5813512b20e5c5b386490b5648945518dab15310e5e014886d01e6) (q (ReplayFast.packedGroup 6 0x2bea2a2c00f1651150e0078b328a83003c5ac4525801e29f2291c00f157d14860078ae48a33003c564450f801e234a285c00f15a113fe0078aa089eb003c57044e3801e2d6a270c00f14cd136e0078b488993003c59f44b3801e2d5a251c00f17f912760078a90892f003c602448f801e2fa2246c00f181911c60078cbc88df003c654445d801e334a22bc00f19d511460078ce88777003c60843b9801e2eea1d5c00f197d0e3600789f48657003c6584323801e32ea187c00f18650bbe0078bf285c3003c5cf428186e6175444b87a1243e05dc354845682f3003c0bc8281155105e61708179156d0b860078ab5090a2ac4273800f06ce0d1455885391a4e16dc3f98885150e266433996eb135629745398a99155a06941ac80bb25290a060c18ab082f305e455a89ed150d05e61c0818506fe0a0411a8ab5068a05e452e890d054e38542fb87f9155e031c4358587298a0a2455986390382485c225838c85030e040c2836514e60a94b7e87f30fea1fe48f191e710d65b5c557858715662ad431094d325b22ab43439471061e2aaa0bcc38106fe06141b28235156a31ac3f987f523c6479cb6b817913562abc0638aad0b0e0a2423b80bb15661fb40768aab042e176c234913484d357cc3604163846a583490d4151801e329c0b1815109ce32820a8c00f194e058c2af812b094e054464783b108d20a04a2483bf0b9609a481e4281801e0544647846902c60b846534163801e05446478ca702c632841d8846905de04ac191847701c603ac19582811e4201dc59b432ba8920efc51d85cb0b8a4114823865b20850c8e8c2944920710bbe0a88c8f09aa13740b18ca08503003c653828117da1f543678b97193211dc2904281801e329c0bf8ac302a2323c234828119421efc1d884dd02560bbc8c2903508ee050464c8d3701422e5a177c00f194e32840a88c8f076211a4170c55f0ac2463a140c00f194e139c0b14269801e329c3228bed0ac20b82014c6df0051058e0078ca702fe2b0c0a88c8f0a5a12142c2849d0d0e040c19188ad04d2025407281c70bae1c3465584e505023264294816328ba1e5a140c00f194e161419188ad02a2323c13480e5038e1c342d092cb012a14b4242849d020605fc5618539017653340b0879323c6349c95f8caf0d223182134c00f194e0c8c456852d090a127429c8151191e09a421f8441083e1074a99828105de1334268940f24da071c01d89da84d3003c64c8ca70a5a121424e858502fe2b0c29c81510d9e02845f68b97066a4dcc131921b00865084134950b291e4e2c4774323801e329c2c284850a5a05fc561853908ee03a4071856319321b3c0508bed172e08d419a937304c6042490d85a924ca0a24191899e85df15ec2284281801e329c29c89ff0af60a0436c8caf1956371c63042e1801e329c31c864111b632ba0a8c00f194e05fc1dd812302a212dc6574151801e329c0a884790776048c1708c61027204ec36f869109a218e41d783b905de326449780b52692228405584190f5203b4063845d02e90bbe0078151194e0b8463086df09a20ee41d786910c720df439084ed0776048c29c8ac30a52119420d80a10d9e368c2dc8b9717da1e4c063832b1aaa269c3dc8c2c85c3003c653815109da11e41dd88ad15860b8495f87a50ee60bbc2358c9908ca106c05086cf075611545cb8bed018e0ebca62873b09a111aea7a80f724da4cf44ce42ef801e329c0a884ed08f214e495f87a30fc61e843ca82e10776048c56186390c8a2fb495586a9098e1b141778c2d0382355c5cb8d19193206d499e840e8777003c653815109da11e429c8485115a2b0ca478b4b07761aa422886df015a31844178129257e30b43d087a30f2a1f8c17781c1204a19145f68d57172e346464c80ab16c1114665787570c821b4c98c812918c110f604987a882a3003c65384f1001e329c650843d08f214b44678cab09be04ac0a8901e888b4ce4ad84151801e329c0a88103194210f423c852d119e32ac26f812b088a01cc041807d02aa2cdc09f87910bba03fc43f88ab093d1116296849d081e12244f04151801e328421e8ca708f214b44678cab09be05fc561812b088a13ec0a8878b23c620aca9d84b908960ebc81c8fe92772103a222c00f194e11e429688cf1956137c0958a0f061651040b2443d897e32ba21dc7230e4a008a218cffb200a080477042c189ee11e449242338e9a08cc1bf942e84671b0ca7d41d18b462552088c9f10bf1042618e93d4819b2304125824d1e9102962d182190be9022629583450e3621ecb6d890f08761fcc3fa868d0d26184430f87cb03161e549a7810902220b043f38089014a1e143af823310a6033414f863f03a110a60078c4525de307a1c6d09b2492433a19cc5c112e10c962978b9a85c70d94aa042d185a234e48a542d18d0e216469c914c838f282c49d81c710260f8c8bb41c787de5ab2079c00f172658ac61440ad8a7a2742046c00f11ea30345fe8bdb181e149c28c4035801e256c5f44017801e005a010c6210c3e2e3a00bc1c7170d003e046800f0c6200d2007c021006a149405685ab006a005c168800f0f2a479c3c086592a9a02545308b7e815b003c00b8c54804300d42928017001e00843c14035806a005c5b3800f1a5e2a9a00bc8bd015a1384171834b0a4603cc26a803505a2) (ReplayFast.packedGroup 6 0x97c5138a310c1e0e7c0a780c723be022c4f38456810b0dec0be811f033a0cbc15b82b50242007c36080ab0512269c43182d5010a030c51e4085830606dc1d08633065a039404280cd01261084120432d8c661fc446740cd81ca0332120c5a90a4a54bc1cc8578819b2814270810d019a090216ac18311b24fbc2d8826105aa039404280930a1a0cb21d0c5b90c62278427f432d83064fbc16a80e501d61fc48a390d716961294104866d0d2a151a16acb45119e15042a3862709b506760ce81830c720dec0be811f06020c0c0ed8287050a048c31b833b10721c8402b89cb05fa1c4434388d905aa03945a284e1021a104a17ed3190b690b5634385b10dc616a4292958f0c61047e1bd813106a60abc0be812d03060b5408182fd13220e840f3811f050a174434394212862104c5a280e5013e21c441c86a50659047e17e899103d2047c46242fd874a0bf450783a505aa060c096835302621cec14285d10e061d522e8c1db03ce0abc16b95510df50e9616a8183025a0dec9a085d10e761b8498193b900da1d54384870707491b8639d86d30ea9174615782d5023e172437094cb26050b561a9813106f624e416a85c90ba20a3406f85c314150b561a982af12720b6433f943f05aa0dec42e8337141a08bcae14a0b855e1b842e893410446335249cc35327920b544c888c503ce07a41298977050a047e15794cb06a60dec50582af29960dec49c9303023e276a209c5411c7e13821d2c4130749283e15794cb06a60dec49c8d1503d228349538d68941b0abc1bd8a0b85aa4f2416c943f04a61a7442e4a0581ca27d6066968884630dec11848b18cf20a9c1b2838b11761fcc38c91e323b65b5c0bb94c30d26048c45884568037434c00d8fcc924b24940a48fd107b23f3a492d00707b24032443d0751fe6052c77246b3a252406c0a58f0486c7048caf142518c421acc24e84ff06c608a412888868eef1d6c412865512490b761ac826305ba097a32bc6550cad1ace29583450e5a291c448810d0eee1acc47a49e79ade16d24f2c0bb039527864d9861c93bf183cb8949d58c9205fc56049d3adae2b3a064c64329e64c648ef80c9112d2746294861f06a221e24e7d0511e72051c7f649c9a03a3c1c0a591328d370d64159869b05ad18ae315930c938f3cbc2258eda938b15848d649c383260c024cfc345133d2676247878b084e1d62192c47706492336466912e903f0df440f446182da0c1a1d6c99d13920eb423049bd82562af24d8d121226e10ac7af49ad8c3e28a467f49a58c8230524cfce51133126764e4899d07c60f2c791499d9e320f5c8b249938a86152417184e09313321c40c8be292b71dac367878a92ab08dc054809308422902258c52d0a7612c436589eb13fe2bfc26847498a760ca411a82390e9250ba4a6c103148d250e3f9848509ce349a4a0c6a323d9132626482a70546164248ec91d0b220a7c3c8493b8cf20a7c3c549318c42291a492d115123a1e441dc81c50b21247614c82a5091d245e10b8be09227190429046578eb6195a487c29d0532151a32bc42d222916de2ed85dd1679161e0d88a328a4b14942c3818314e9161e2c38a7f0b6e2a0c4898a711b8e29cc32b890f14dd16de48385b714f5241eb368e148b6f14941b28a81118e1fcc8f192bf02ee186c53945878a4a241c53d85b715061d342c345b78b6e244c53845878a4a13cc29c88ad090a11dc53c86cf150259b45378d7b0b0e22146938a8292270cfc1b285251aba5bac5048a7b0fe6048c8ed921f0d5223ba2dbd66d0b6e0b1c5378a73121f0dec1ce82af14ae3a144a14907adae478c3f988c71501240e27a94d909fd23fe2bc81990b7523ae9fc94c291c3169416b41578a8e18842a0409d8a5621347328a47110a0274082815691b747a4aa648d38ada4d62467d0231fbe051c78647fd9dc2407c0a68fc48c9f49ec327446388c6188c3fe433394f2188456a42d58666015c16a48cba8be1c9a1b6c4e309b60db42a248c181a223d245ec0d10eb122ae1bf8235018202dc1ae81631b9913262a182a50a8d0e961d2822326fe1322449c359067625b451680b3109521fe30f8a4690df273c51b86650cda46f2436c29d0919216630f84a290a70bbc14e84c890970c7c99348498c421642423cd830a4121163578d850e4503060f580c0906f0df412794d68a3723d46ae848e801f003c28d482f801e2712412c00f2bc910b6007842c903b003c412408b801e022a2d6c00f0b59204e0078dee8ff7003cb0b47f1801e583a3f7c00f1b651fa60078e928fab003c92b47c3801e31da3d6c00f13591e5e00789308f23003c5b4478b801e303a3c1c00f19cd1dae0078cd08ecb003c571475f801e333a3acc00f17b51d4e0078ab08e6b003c60f472b801e31ba392c00f18cd1c8e0078c5c8e3b003c63e4719801e31fa36cc00f19011b160078bae8d87003c65946bf801e2b6235dc00f198d1abe0078c9c8d2f003c66d4693801e3372346c00f19bd1a2e00789d28cf3003c6534675801e325232cc00f191519260078ca48c7f003c4c44631801e2de230ec00f1879182e0078c448bfb003c61445bb801e31322dcc00f189d16d60078c508b57003c5c345a9801e2ee22cac00f174d16460078b928af3003c5db4573801e241a2a9c00f16a1152e0078b1c8a93003c5864547801e))) (q (ReplayFast.packedGroup 6 0x2554083808503ba49940b180950c96255c285876509c21d4c293861f06d6204450a892b102e0aac09495ca820f16244494001830a08a424e83770ea604a4115822d06320c54113850f03320d1c3b295cb0fb220cc16280010fca1e9c95f4001820e043c15681290e660bac2de81c90001070e3a981c309390cb61a2834f0b210bf617e85fd068613fa17ec33f0692148a00bc0170e690bd63a984f50d621482161c5b51b8e16ea15bc4570e32371c3c1428786d61f9c11395cc850b0dfc1278a8c845f030c29f420b8a6619d2104c2fb114d079e6158a8a836f04a40958c6c82df060c005411f85121f4c14640cd88762172022c63129a61872005c17d036e0334005811f008a14842da810d148e183c30f810108b901160b788970ad601120b7c0cd06aa08d41bb80850b1220e40058045023e479c0b784ff069657ac28581010c1e225439486d10d1e13d20b7c355244a002a066c1b702de002c02286a9019a13842a384e306a214ac31089010e59033608f816f019a011402581e721be453c10682091e224f4c83f41e7823e01140b780cd009625cc0f381b700161c241c883c1168a0394075809f0b66082c70190d505ea198414290d884170a8c335852505fa0ee2066c16f0016047c117800b0a560d440db811f019a18c42da82b710f106de0b7800b008a1aa408f86cd036e05f44ca80930416437a117c09312061492105c2a30a4a18c42bc92150d1e1774a3341b7808a1cf439d86df0d9a1c840b7800b023e0ddc0be8391041606dc11a922f298a08bc17a41b782fa024c14394db036e0b0cb1387f0850f05f40498b4501d612942d988ff0bba435433291488417263c99d85a30b3e56fc049820b21ae4544b8380eb0cca44da105c1bf0416094e15b863084171a3ca9786eb0a4906fe310857882df06fc0b7820a837f076c022811f06ee0e4c4ca831f06422bb443194d7078e037c07185c90446086c2d181bf02da1314369840f13e1082e0be8045023e082c1978aed0eaa1b4c381870902da18dc250420b83b6218c06f822303471c1c3aa416f83b601141bb967123ae1b740b793cf0ab21cec06f828b0446086c2d1833682df076cb38832110c620dc46b80df0bda0442005c00b0a82076c0be8765023e16e402286a92ba6115c8eb86df0f061a4c26f812b02dd002e0be8765023e16e402281f9021a082c12982870b525184a6d9451036e002c003849503461daa143c04506ee0d5411a819f245e036c2e4923d144e266c9b7425380ae079c12982870b520d5411a82f4850f07e411f94db2896514498781b705863d041268fcc8417047c2dc817d0eca04340fc8287041601140f38355046a097c2c482f501ca24fc7014287850e16a41aa8317846a2482143c11f0b7205f43b2810d03f208fc10541e9a212197488540cd821a54bc045c9310af10116022897103d2079ca80837b02fa047c0c1808b09fe033431892ff046a0d542c480e301be036c4cd8a3d04be187402b804308ca0be41fd40cd8b7254042a58971056e0a8c17e85b50d221c2c92e85bb219e43642ee844911b5022e0c1804512e2540408f808b019a0a1a17ec82d2a990a1e0869501041656943c9879d1122485442685792b6a1c2c1dc420b8a8216a415196432d1103360c181e903ce047c1bd92ff046a0d542c480e301be036c4cd8a3d2436097c30780570086043417c83fb148e11943b5408b830601144b881e92a020dec0be811f0eca138404585210e421dfc348874b0e160e4435f8511120613d409585250bba1a3c11a82f91072408446c902681170dec0be818309c21d9408f95b5110a57ac285808b0176266a045c5252c4e2c0a022c11f06f605f4022899503060e4c18f8303019a021418081db050e0bf4105808a837316a4292863107720dcc30a408b8306022c0db81b902da4b04914408b8c661fc4045970726be03ac072832d13ea26c42ca42fd824626542a0854709c2152cad2810d0f261e748f188912abe138c96093030c42485425987151fbd082e1bd804507260c7c180828703d2076c4ca80cd010a047c10542b989160ae409f420b87260c7c1818301030605f4b13812305fa4c0c29992c10c9e48a410542fd85fa4b0492e832d2b2a16a429286c50a56043418b8fe309563f62196c631056e0a8c196893d0e2a36ec2d886f10b750cb6b8390671f3243c407580e508961a5217ec63905aa565417e42d5a6320ee2105c0eb08ea4f7c10542b78c4216e2022c0cd010a0e4402241af835e5c345a641af8c42187c57b408ba1ae451c1049078810b0deca514045830603340be811f010a002c04580450c6606bc0ed819d056e1fc4161d0d7228e08241069079007a3c3215bc19d0c660e84a18944b0fe241e48a98199058616a45238524835f060c08f837b02fa0334afc828901be0adc111821b11b2010c0d7814f0eaa1c4c25042b78c6606749bf944b0fe25c520cec5410a8e13844d984da819b0a149c74045810a002c05a809f0116047c02288632c4e218c1bd8289107205f408f80cd01d600ec4a585b1273903360c180ed08ea024c5a285f90e9e51b2049c5410a8e138439c854a808b021400580b50116060c0be811f01c6037c1438093125e086c3078dbb12e601142a0894d09c1024eb2282231b761102045c1830c720dec0be811f046a162406188392436) (q (ReplayFast.packedGroup 6 0x27046c287a10f461e543c787e3248234640b38155097a2e3404c804f010a1d8c5f1877d106201e20b2c0890016321c32c80cf192214ec0f587a10f461dc40b281d30e9a11dc69d4165801602241718413191e0d443ca852b02ce02540b2810323ce553430791f50d0e137cad28c230cb214bc0678c91109a2e341338b2d0bba1bfc35486b5074a29642b18c1d0ac220d20f5c12b0112002c64382e100160224643826f03a6137c6478659019e324429d89c105c6104ca97964911e654ec1cd8c2317c60c541af80cb03d62e344268621110a22347328a4710d600bc0828769084220ac25e84bb08a60ecc225844f08fe19bc30085d885c30224005826f03a6196464780cf19220b8c209952f184611dcb248be303d62e343108e65148e025408193a084df022400584a704de1962067c00b0112323c17184130a560d4400580891382530c8f08641112e033c0659319003a18840784291821a58fa137cd8511460e944c285028017060c00583a504fa11c4171841304de074ca97830f0f2a479c3c0884d2a9a0254170860f1d6648f42d685f910a64352137c29100160e9423882e308261d3c1d589d1257e4bbc19587a104de1b0a148c00b074a0dac0948471071a0b8c20982910756043c177861506ee0d82148c00b074a0dac171841308e214ac1bc836705221b0cb7f836086cf0de423882e30826074ca9783619cc20c3a005c2e3082611c4295838d00160bbc1b7810f07560d8496086c32dfe23cc3c6830e86c30b8c209838d08e2002c177810f07561d3c0e9952f061e0d4c1578af112f50b8e0bf808902fa1962123c48526e508ae0448c870c3e323a09dc0c717b90226123841305c60224123841317ee253c463805186ca1dbc0284089827602240bf841312ca0d841158089068238541b382c707490d9e9608cb686c304ec115853b01120d042b08e15196e12141638a09074a0c8e091894884570d94191813b0a06022415294470fe6478c29c834109ce12140bb82c70bee048c1d280c7099613341bd932b023d022619180891746331409d817f08260d94191822b143e30e2115c13b02fe08ac2094089827605fc04487f510f6104a044c413068604ec0448ba1010a30dc1638d5d074a282430d8cb681130d841b2808886c30f0404283430276175428843239a7e122c09d424782fe04ee23883450646121412383ab06c21b7c29e869125820e043ae8b3b09d604ec6c84361874a109c238424788e20d1412383239c2a1b0a123c24708e2360c177834506ce0e1c3f991e323b613ac1b0424788e20d14afd83a506ce0e340e98247070e104c3f989531b060bba0e9c32303a6060c64641d393fa0d9428c8413076a330c66081d30782287c5fa8085186914660bf8322876b33041918281196a4bbc1da45119c2a30c2281ccb90a06104c2888933192114460c183aa8a0705fc1d54247868a0d9c1c387f323b653c48f18d8714121fd48f38795269e55348fa87810b261a240178247024e049404386ad0bfe24d2252c4f3094112562819718891705fc209cacb0a32104c0c18ab888431aa42b087468827108420943b5876a0e92210c5190a72108456692051286555a210c519084e0e9429d84130dbe1a4427384d113fe4e12209cd4f158d0f064638965124601461b287f30fea478c02843b5876a231c3f991e32dae05fc56343b5876a1fd446343b586ca287c3b7805d068a1e543c080951c2a2e746188335240e27b45f843a5874a315c63483450e4a05fc55583b50ca231921dac3a518ae353c63443a583061c921ccd0df227619b48a7424586ca0234246834b1aba125caab87f323c6476c0bb812316760eec4128736811b0af43778399073e146c24b87ff073e123c3f787592a5e127434786ef06960af491a808d0fea1f6c12288e3161e1e421ccc39902fa0eec1a5848f104a22721cfc17d073354bc24e420986aa56fc9e0859f04110d1e6fd92e086330abc1ba8566861b21643c542c5907e0ed2119c73b25f2093a116c353279107260d2869a821f14ac41e80c880d301a49db408586b21c84482837f03d608d472286c124ca0a244aa864b02c6041c4ab81dd010a01ac0878183039208b40a88ab514d62b541538465025203a4804422d83d60dfc48287211c8a1b04932864b12ae08d4144835912aa041c0ee8085021e060c0e4822d14c62aec55682a7117508b638d81eb06fe24143908e450d8249941ac810f0a76058c04a94190a4e187c23280251a0611f4296851c83932414390837f1c8a1b040f5835924ca058c04a81c90a5626b40f5810f030608d4390837f06b2241472286c112aa041c042926502c602540e4822b18b21e04b30879284570d6442041c9821e060c482872106fe39143608235051207ac1ac8955020e02140ee815106ca0d0c0e48b4d18e60a9c2cc41c9821e060c0a8837f120a1c8472286c103d60d649328163012a14a433887991036043c0c1815106fe08d448287211c8a1b0414481eb06b22554083806f275607749328163012a19342328a150c1e09840d982330be6220407483ad082219f4706410f920a1c841bf8e450d8208d414481eb06b22554083808524ca058c04a81c1021e072439589cd0e3107261b58129257e1e843d187950fc61e04175876b061a14a40b3410f920a1c841bf8e450d8208d414481eb06b2) (ReplayFast.packedGroup 6 0x1b12252c3b12615127e1a8834f0a49122e6b2879701920ee2238c68d2c920eea236c193179911a618a83df234107ae2db845516a5042619495b70211075642781d507a607aa1e4c6c1114901e61e4807887cf0f2496a43b787920eda005c3e7001511562ef800a87d30fa400543e587ca002a227c4690015108e272800a87c70f8c00543e187c2002a1f6c3ed00150fd626e800a87bb0f7400543db87b6002a1ecc3d900150f5e1eb800a87ab0f5400543d387a6002a1e8c3d100150f3e1e7800a879b0f3400543cb8796002a1f8c3f100150fbe1f7800a87d70fac00543df8bb6002a18dc36b06350e6e1a487dc861f0c3c1cd43c186b2275a13ed28704f9005e3a7801686d322544f2436386fa270a014c53d00510cc600187fe83471cec0d1419185320642177c3310d0507462e381d0852f15fc430417b86de05ea136c36904d9082e15e8afc83e310ec4be415991d65692009c0131319034e0b6863680070f04001404587be002a001c3f5123e000c6ee804501a605642fe8523021a13ac0f88485148e126c30f820a82b30d941fa8003008a034c0ac8a25052e1b2c29e96eb0fe6478c1b2836302ed0a5e31f84ff05de152a0acc91f07ea034c17e804500060dfc0ac8365070e1fcc8f1816b04774afc39a416b86ca0e1c0b58a1f0ea505ae15687f30e360a1a0acc5fd0e46296c29141358bfa19d4232841b2bd649e422a40d38006034c6ee864b0a7a1b2c275932913fe47c456940d38006034c27581591bba192c1bf853d0d961c840f89329090a2b4c29a89a7047605ac24f40d38006377432580d315a50116001891f008a247c33c83f50b720cfc1638718808b289420940038006247c33c83f50b720d943c58679067e50aa001c00307ea09144f68003808a0fd429e891f0d961c8424785fd00061a4424784eb13fe162409a80d1117e19d2001c3f5123e1c8c2fe80d114b622fc0014045923e0114247859104520dbc1fa85fd0cf2247431082518f8e1f340c84045923e01142d4891d04a1011621183f526260d9414b804504520a5c36588bb2b8a1c643f987f506fa1a443e586391c0225fc3b344238f160fd412240038a46000c33a425187ea0914022c365123e0cb41c287f523ce0fd42118631008a000c1284423923e0cb41c287f523ce26ac3b089150a4a000c2ca4245848a23d2210c7d115390fd6a1b83f4882f478c20ad2bf0b550fd648f83f50309104e458854088230d4438d850710990fd6365874d09de1c5a1e0c4ef09610bd69c7929d06020c7c51f42c385ea0b0c1dac71d2a5e1cd2161ca5b05850bd63a984ff05ea341429043b38dea12b425590148763170c34043ada00e1bd425790f2867708d41aa837706750eae07b813d0da64c0a1d4c64109c507a64378a3703d228dc3308667221d0e968398f07040e43421cfc07f00f6007a1cdd149226a199486a438d81860ea21b3c42309210d863fe835f936a05240a58ede828f3c3c81281471fc1035e00c801301ad08965e28224816702cc94a86b6838f071c20b800a8657402c81c8665208d0c56236800a861f0c5418790d0862b19b43319138862734344b6430f8cc24362177c05113310b8e0a0881320990b860a08813201d09f692e9377051107fe13785a883fb0b8c29241c38762002a0b3c54b14b61512000ce67000209f200bc16f05c1000648f817d000213fc305852b06a204ac00b91d702821cd41b592bf26861e843d281030f2a20540b3809512b2182c09581f90c620a8c31089a101423fe480788f50c3a234ca6d825b1fe2002c3df908903fa07fc234892507e9005e000891f0c1604ac0be81f924ba256431882a30c42268447a816f0d9205040fa8db7200e403c00980071f06114c1d8893d0242404400585b11b25000648f81f902fa070c0b786c91026050400081f50026001c090895903f254ac17780170332296c29242ef9f863fc408682a30a49000648f81c302de204c0be8959069607e438d82ef0ea60dac1568525054618840008bfe85df14acad28a5b0c2a1e4c18991e32c0a05d438f80168387247c0fc837902fa0b8440981412566070c3ac8a5b0939070e14e8ff903860b8e1b7861485c34c448eb8d8d1cbd09f6733817d0b7613d4295827d02de4b042468db50d2d09f673385bb02fa13d452d871c84df26843c5426794b616d2115c39f0f1507ae43481eb1e96092c7b641eb8492093484541d791fe12ca0e9c5ab13661caa03bc0770015073e20a84a90015059603693b6826f10441d6800a825f1e7c0bb40cf8c8653cc42a829911321f3c4bf409986b6075a044c38f07220cea005c08905c6104c0058659019e32446478099191204bc96083a50baa09f2097c089001619640678c910132322427384b103a61214647853b05c6104ca9785d518461e840978a03257a4afc5f183a504661b7c955412f8112002c6478659019e324404c8c8909ce12c40e9852d05c6104ca978c23090a321c1159681136639945238b8d012a040c16e40998112002c0b2842502562624044800b019e324432c8099130a074c0b28c8f05c6104c050952f171a02146114099874a002c0448d850f42479c0b28c8f05c6104c1a8809903a60dac3978687026e4d0c08184a50cb102661d286b509be022400582e30826323c295812f039e308c5828105021605941a880cf1922))))) (q (q (q (ReplayFast.packedGroup 6 0x45d2099c61302650f4688d912707a23c1a01bc0eb0b3e17b42b4932b006e3c3489683d1224100de29085a30bd607e401b91251e0641bc866875d0056165c32f824b07021ebc89187d71bf609ac154457f837e1e0a01bc5210bda11ec21285692656162c0fc85d9006e15fa2ecc5ed0b4615a499585d88bbf15e434785a88bb33b941e89070806f00dc376457f9dea0f4486745218abe17b42b4932b0ac6156429045698bda17ac2b689f08ab315641ed800b22d1148646488c30a3f0f448cb450f8b625642285c50b22d63c541ed91608a17142c00583d12309142e78f83cd1e5113fe6a3826b1bf513ee412911489ef4cac77844f58bda113a270c12918b5136647e954c893b028466c4469862a0f7c4e2846888cf149c2958aba866713dc207425b8172096a13fc44f2366203432281c3134a463c1ef96f3235909e613c83cb07ae3c7213ccf2707c645a2128c5250c460cca010c02102a108be68a936b132108a609681848197209405b8d230195089e6c1845683c70d6435541a98fe218cc48e91108293384443d41279a9e1b1207ac3310f16592434940cb8a0e195a04bc6330fe2444200bc185002e1d4c3b280970a4a127c06584f502520494442862101e904961b592fa81eb0daca6987290e5a142c343851f09f64afc3d1924112ea1afc24294710846581c3e440cb8196127400b875301ea13fc09483771cc21d3c2908913263103d607a80170ea60ab4065849d06ee1d9404b849f0a4a1c6c27a8287110a25ba07ac0170ea60ab4065849d06d60ddc3b28097093e1c6c09492bf0f421e8c3d387670fc6226c11382eb03820a2c31c94f10a4203c63a78003126d032e04b89a10a49025e00b8753012e13d41aa87651b8e14841bc80cb093a08d404284ff055a1a3c09395cd11d9032e00b85d90ea6025c27a87650e36032c27f82ad06961a3c13c87d9110a53544218729032e277c6f240cb812e005c13584f50ea60d542bf84e1257a1e8c32284f50bb21e3c065807301060552065c1a50bb235b4a5e85d10b8e2c8c812409786aa005c2ec80970262127445496010a41025e00b8753012e12744ac8521257e1e9c44d94f2812f025c4ac8520812f005c3a9836b0bb20ddc27f82ad257e1e8c3f182eb03824b1203ad13522360f3c8934017802e05bc24e40178eca0dd407884e1053a005c292849f00ea13fc1a9812d055e049404b874f1d0a148203ac0170196149200bc76501e21384287801701ea142a00bc35501e2138414e837501760cd400b84ff055e39640928c7b1caa14840c7864300ea4c62092c4e109ea24449c1401786aa03c4270826b0eca0af4423801709ea1a3c09288e729d5049627a80bb09aa137c21189a90d7e09fc4f4869081e3211c3b2812509fe03c42928355279e09ac3a784f50d1e185c44295eb259a142c09380bb03520cbc11c823706c655540f180d10c8a27a47d041278c1e187c13280bb0a1504961ba80f10a4a0d549e782af1aa206940928127044e4ef4b4f91d0824f03c42928355279e0dd43b282af1aa204943a784f50d0e0dbc6e881270d521b7c35f812b2c92137c3d087a3128e479c3b884fb0df219a439341278e420abc50c8375280e26443bc806b03c61a442c487b8824b14843aa864326321c0c03a40f186de1d9438d8375069e0a6411480cb09fe0d4c157809723c61f2c74287e711e6148435f86df08ce1a42065c22905321d94310836f04a1025e31087c5110a25447528728800b17642ff83510a56204c09481270f5a186c081810d0e6a001436c89d10e5653d4584871d2986113c8f0864107be225c065801d10ce1e5426c80f0800b04a42ec861b021a1cd4085814902061eb409381250bfe14ac38d8813094e1c84001853d0e3a08bc3ac80850b5626cc310884d0e5600947328885111653d494b80970ee20f7c20c80050e0220a434487ea845f04a440981230bb2186c0868735254e040c0c285690bfe0a7414c85450b56177c03d822e8ad30de4001871d0a7a006c27483df0ad2435230dc1290bb217fc409861b0e6a54bc38e815900061b6230dca470c4216ac307861f0e5602ec9a7879323c64f9c300d2bd0eb117fe09487188bbf04c40918d6d297a171ca048047078614fc04a80bb1cca187c094872a8bb7202c29f45d982521d4a1e1cd6d10ae04c40d281f9047e0af438c878b02520f0c4ac88a908ad0f0e2f88ff31dc200ac1e180788ba347546cb457f83f2177414e8e9a8a4715fca1e8e5887e3073c2b1852307e20f6c1ee91b68b7b3cbc1e8918e8b6f070c81b43f19e4e463c8cd855f07e2465a2d8c31d26a5166622a910c870704ac802437186e20e0c1a285b88b27163c01995748ad70ab41a5826c8acf03fc99e44af8c6a2f4c25784ab2065156678e83cd1e4d148e79a8f3907b23c9a28dc4510b6a1a3c22b408d811a123222dc1c308b508ae246822b11e9146696483b68a231254478442181d641ca0c8c421032109ee409827784f6144413b8273200114467c082751f0d09ee7fc901104f63e0a25ac69f0a2244a425a91428a2312b44664507855e0d6419a8235120a4f9c1bd801504bd140e1a1890889fb4ec4abe924c82ab108c0aa44ef967213ae25984e31b8e1512272c0451e11137627e95d8899746241e6916e897b53cc27144bb889e115433b44b1865a18842c884a99c2a) (q (ReplayFast.packedGroup 6 0x35e4128655052a035ca06800520a901060be804106ee0de41ba838f056e13bc10d8197020a52f41614105802e122c2c54041820a05f4218815700824d04091821b034a05bc00b810b020607fc9a18a4706de18843c841118c1e181c01293bc821704140be843102ae01049a08991078e08a410d810b0e7a00dc0c98699055e0d4c02b82d90d0e04442998475083a103c8e4969f09210446082804102fa10c40ab821b021606940b78197002e175c3f8863312b6291c295814d02210106082817d0862055c10d810b2ce205bc0208355034e06540df869113b6170405489e8837f023400b80650d9e19140688fa10b820ecc1b481aa832b01041aa8393020a05bc046817d0862055c10d810b2ce200dc00b82ff060a27e40ca937d0dca1b3c0d5c6510c390106082816f011a05f421881570436042ca7e864b008206ac1c981bf13f20d842ae86b717a906fe091816d0d2236ec1d988191342072c2ca41ab87220a3c960816c821705bc3aa8393025a0d5404694fd0caa1adc298410582fa10c40ab821b020a1d541c9835506a653f43259321117104160be800502fa005c0828189076a04140be8017031214ac21881570436065c01b836b1b2a16ec0d58355034e0e4c0df808d03ca09a430581412c7e40147708ffb0ab24094085804c84d352a44fd826883cb02342dd818925fa0ecc0f289f304d31b3c30e41e58d3e182a0dfc3551aae08d40cf8269049d06ae0cb825329fa18c49908d6520461a0c04641898d1e1e0a082c17d0862055c10d8037034a06ac082817d002e16a41a9839303120286050876a831316a40c4826f04660a320c4c0db0312050480292a70d821a320c4c53d071213a4517410582fa10c40ab821b034a065c00b810502230d4c01b8579037e35940128a47091a040c4c186830bce59fc066410586a605f421881570436069401b81110c42186430885ab06d6005c1a8871b257e4d0c3d087a3021604148f38af10fc647d415589830d121d9c17581890f2104460be80170862055c10d81a51cca02540f2863311a651fc0888605114107960be80172a9a22143ef91e3148e040c73280950a560d4c2188157006e175c46781410a7a0e240f28687029b3c340a688ca83cb233c16c82ab13062c440768601080a0dac0f282ec82af005c2a084b32a5e152c48884eb000a129442b953902ae2532252c4b30a8a4b8425294a90aa61a7e0a08d30886307e459c8679071e1d542d1933b094a14f434d8813028210c234dc911060a05b4add46438b1607e414e90a3222a190c40e46958b06204a347c719104216e2346c5a905321e2a2c1c37f0b05179e0b785e70db613e4409800f02824112341c8d3127a0a12340d2092be909d68ac90df04ea42ba17ec5410c3e188426d97130a8d05ae17e85410a86264c0b5854a8cfb16ac14c87588cf323a46b8462794764efa2edc61514b60dbc3ac45af8d8e57e228dc81308e3557c23844cb95da2584ae44035806a19e409044518f6e183c2ed42558ca254bc12a857886131a3ca2f92cc822b14d493281150b5d095e1b283870fe6478c70a8d8701a2125a090c67d07760e741a28365084e0e1c3f991e31b0e031c0908d29030904861b2839d068a095c27183870fea479c1dc8627054206146c584cb0241095e213867d07760dec1ce834503b6095c3f0934084af0d1434083650b6a0e1c5048e15143e1fcc3fa87f702461a3400b91e323ce1dc46c38627018e095c583830908a2146c35484230df91a061b28d37018e594a33ec9ed073919e63a8839c85ef58c4ae482f71d1d188e3ad86228cef1c3c0e34427884e11bc32084270ce24c642374113815614dc05c89670132044c03d8366858f0b1c2d54427873a0d143cd839d08de109c36c467182521c8a32cc81310c9195e31987f122ad189e1dc94d308b90e7622b839d0bfe12da1cec4570c4e360c3c5839d0825189e2dc834b08ae1e6c0a843678446301c313410786b2041c1b383128243589c82f403f8f660484021803f109519463b5952f0ebd192e10d8223008653f231ac33b0c65189e0ee801e8c4710b427dc65509f5025e3ad84c9012d186e14f80348c2f17b452985f08c270fb41e980451e2517b62fc80372459148613c85208bd711cc297840b0aca0394286925887130e2401b85f8850f0a1c3c9426d855a09b22ecc17d002d16f672781848b171d642468dc7077515b62a4875911ea59041dd45698472063c9c741f7890a07da2acc4f9001e407a28fc1030b5d09ee13d899c811b1e2c04688f489ff39540f844f58386464210ec55922fa147c79a40a7814e08740584209810a08221d9c5f9006e4b2a117c3c5045d0eb61d983ac86970cfc1a5867889970ee427181990b690f461e884cb008a0f4c8b343d1a34645e41e59192809b080402694271075081e015820700f104ce88d913300163c1a01bc4f5006e17b4099932b042e0f42099c4f5006e167c89b8133006e13d4868413383f2167c27a80370b4641cc12581330f5e1f5c3d587b50ada17b410d938909fe17ac2b48d590cbe462c6a390c08ad337ec13582a9070215a43ae90b321720f342b090bc8ad3351c89341338266446a27fc5a309ea00dc839859f0bda15b40fc856904364e248d89175218643fc8c781330f56197c3da84ff236515a627a80370bda085c99585218b7a) (ReplayFast.packedGroup 6 0x143c0d3807b8006065a00dc0bf02fa01040328707017e059c38985e5006e1d6c0018889028202c448e828506fe006c03d40b185d20eb43e1407b8e0e56e200dc04100ca1c1c05f81670eb6000c0a088130e2601ec2f28037003602c40cc893d0402408a0cccda10575006e197831f08761eccaf9801b050a24720b3c30502fa1d6c1be800301e70c04065c2b5269902fe38380650bca010401b80bf271e06141ba83010b5e0ad4011839f01be039452740bf800a01043898707002e1c3407d80bf019616a415287d5096e115a065c0411a661c1c389870d01f6005c05f80cb000a03cc0978167148e040c08682db0c61059e02087070e261c3407d8017017e001432f82d50e9e0612097c62104923992079d3871fdd032e00b87190b56259439180050e9e12dc36c40bf85d21c642d58621129a006a032c065017e012c06580f30e261c343a78e031bfe010400b8073025e05bc9c7830512ee048c082815385060baa097c04101f6001480240fb80be49b425040f3a1be032e05f80650dde0104699890f019603cc307865f05fa0a8c2d48791000205bc00282d481e70194065804b017e03cc8eb80030e16204c0a08dbb20a503ce487801701e60a8c1dc879102de001425b40cb921e02fc00b8065008234cc3a780fb019641e4079859f1b7618bc151860729ee1e4207dc0411a6603ec307866b05fa07ec07590a681f7243c07982a303f61e4485583770b3e054a079c54109c60ea46c440cb8cd6108205fc17d00cb13240328427000609ba032c18500ca010405c80cb017e1b4407d81cb0be902fe0208065019634cc26490d705fa02fc001839d065a18841dc8d070b2102fe03280411a6602fc1ad85fb279102fe02080cb1a66132482f80bf01e5032e29b80b90b3e234c31785f50c0a102421f40bf808234cc82f931321ae094c17e81990951019626487f10c66435a020c04102ce032c0c28065025e09d4a2593dd169e02fc04b427584ea0104032812f0992032c0b3867905fa151c2a1911113ee1c1ca5b42758082019409781850b3e18cc469862f0172107445085f4825f019402081850196059c05b8a9f025e10b413a8b4f051e0a5c38985692c961c3c2c04297924e4c42147c0cb04ea059c1be86cd00ca0bd213ac065008204bc31141c5885a175c3078b2504ea350c0e24275891e216c237412f808206140b3837b03ca16f4904922e80cb01040c280cb02ce00dc097835d016e15a4132806503ca1a02032c12f0082061405b835d02ce032c01b856904ca52f42f285ef00ca1d6c59281c504ea123a0e2c39d0eb609140e2812080cb0cc43669671060a2254032847b01d904be0b380cb04360104097877706621b345a7830502da53f2097c1670196086c2f285ef00820dec14b8a2506ae1d6c071931d0a41032e02080cb025e053e48e8286825f032c0b38041025e0cc40a7828a824f16a4093859085171d742099457099212c4888414f8082059c097875d006e053c1bd828b047a02f2097c16706f6032c02085d7051e00dc176812f02a7234c6dd893d151904be1ce86210eba0aac79d8153073a18842fe864908de0c244b78373029604ba176c39d065a0ee446a859085574d048ab90df0246197c31082d4851f0104065875d03b1032e020818502ce02dc54f80cb06f607942de922f0d024b82065c041030a059c1558331019601040b382ab0662023430d828e855701040c28d43011a0a3c14f86af0c920dbc29a851f2c7d0a3e02082878eba437a0b3c041050e1d740cb8041050e06143ae8167084e0a3c48e90de851f0d7405b8a9f136e1604132828f0c52249c3a1428f8c4e4dbc0d2827501190a1e02084270006059c409814104de10b42f78287051340ac389901e850f20bc1fa829f092d09be0a081bf902640120b3c041084e059c00b81e5037e09a42cf868284d3109c00181411026408c3f880b9040340ac8028f430e261324126901f0bde0fd436241e58b7a03046ab88fb26dd06fe3ae8427037e160c01b81d98992437a0dfc75d032f204c49b41678082076206bc84d110a478c4b28844808305f402080d7032e05bc00284b702ce115c001874f0cb2050473090031dc60794100854082cf010406b819702de05f400b8005096e059c36c81bf0e261c341c882670b6a04c41dc8621148e040c68682d906c22c44144426786a21c6c15682872b4906fe730826682cf05bc37780030e9e00040a08e6103ca059a0cbc17d002e01040df91d704de1c1c1828123020a09a44c882eb01ae0c040868a470c1e065c17a944a832f086c0cb82ab051e005a175c5b5115223d2147c10d0a560e6a137d1d7034d06fe02080d7037e000c3a78659102605046de8e6120063b8c10081e50a9615242a2856b0a8107963a789590c9622e20dfc17d002e042c0f28269032e122c0df4269843619e40ca41e58216005c002826903ca065c10d867902cd09a60858cf90f4209a4aaf83ba84d3042c67c897a83cb005c295800503ca22a42ed88f483cb1b646ca85b4832b15cc0ca8548834f1954412915881af05f400b837706f20dd41c78b390216035c0d381bf8eb21e4495f879f1099069e00b848b032e061c10d8195821e138a085c5ff020b115c454878a81af2ce400b80d7032e086c94281050a91035e59c801701ae15243ac94bd2b2e23d2082c8970979))) (q (ReplayFast.packedGroup 6 0x1e86f8007024600040be8271002e006c0ed82150d1a003414b804b0f2207f4318404b8c4204bc84a400d8d1a005c00d8001042a195441281b9025e425a003d3cf009622ca000c01b0b8e003403d800102de5c240f98e2f02fa001c00988b90b8e38bcb8480a6800f04b438388c4800301ec006801b0b8e24a4a3595a3249207d41bb800700d6025c9ee817d0126000473087130e0e1d3c267881304de221c811865f04960b52049c59f0dce18ba000c01b0b8e07d404b806b125201ec377800d0026024c0538fd5054600142d480010371029e3898360812f006c2e381f5000e568ca35800d06aa04c497f8a3d2b7e02ec750407b801a006c03d8755012e51ac10480a70036171c04b81f500d64924494800d00f61d541bc93bf00ca07440be81572e0e1fc423a86f7074a134c33581be814f006c2e3809703ea01ac92495a328d624a4006807b0eaa0de42f9856f0ae24efc951806503a251cc197832102fa005c16b81572e0e07340c482530c42090204bc07b0eaa006c2e385f303a200340b789111c5e023404b890f1bf61a441c1807e812f006c2e3800d02de38bc03d875506f24efc0e8835504c20cbc04b81a30605025e0068911003605f42e3816f03e6004c0468e2f2e1219140a3407b8036171c00681d100ca4efc9d4865721be455c23a866b2275003600d85c7012e00342f9875d21be061447d84c8801b025c00d85c70096029c86f84c9030a0d7405b807b0182058c006874480f701ec04b90df09920614428870f037a0d7411a8e4b1c92006c21382f91171029e025809700361c4c3ad800324ba029c26480b1096a050c2e6818481631abc1538552814f006c025875b0006497438984130382175c86e90d3219e12ac3578553068a0d941c287f91412052c10840978036171cb848e2f085a3bd480290df0eba1c4cab1407b8036171c04b807b28d638bc6968622812f006c2e385f30eba437c42b84c880f701ec26480970e1a1d6c001826f055e06141ad8bde812f076403dc119010a109a032c5f9006e17c2020c0030eba160a00dc07b00ca006c04b8041030a109c00181e5102605042169004808305f400b801b0082037c0cf8355012e01ec0728065014e098c12f832907261d3c389870d164a0f0407d856d000a09da053c17d002e006c02080df033e0d5404b807b00e606f4053832f065239843a7870d02160b64081800525d1029e02081bd02fa005c00d80df033e0d5404b80e504ca029c1c9832706f2042c5928af1052a225ca6183ba814f006c02080e526be06f402b817d002e037c0cf809700f60cd43a787130e0e022408582b119f24cf43d084cf0a35025e03d804101ca006c04b8355279e0dd4383938f253a06f412f4097812e01ec00d804101ca2a7c06f8065030a0d7469481c50ad2099204bc07b017e010203dc01b0082039454f80eb01be019497085f30aee170c03d80970d22207c05e85010a1a1d741c8843f0d36265a04bc28d0eaa00d414a8991011901ee00d804101ca2a7c03285f30b8615dc06f92e1051a17e420580eb00f603643aa80e680f70a344098141065609dc24b84df09190196020806500f602fc0018141003625642f280df01ca06140f2835d13d209ea03dc0650082086401b801b00e601ec213835502fa005c07283170216001429f815280f715a42c0818506aa237a032c0410432020c01b801b0be217b42e080650eaa059c04b938f0b0208a404680df0529019601b8041010617c42e085770bda036427c800f00ca01ec065836280cb204c0a080eb0655006e020801b00ca029c01b80830be217b42bb85c10b8a234c058816701b2204c0a084f9001e411432f904682cf1d5421380df0a1e039e14a858a816302c406c8755222203ac88a865d21fd03663a185570eb902c60a084f90161029e0328041003617e4a2b8409080601f420580d9028249b4073828702ce029a073c0650082006c06c8141094e17e403e926d0816100c20494571a66132448780e702cf1d541bc853d0889039e073866b16c60bf2073d0c7233a42540fd85bf00b6351c99983b681b3010400d85f928ae019469980d901ce03ce07281ca81cf1fc426480e71ffe3fd40fd817d03390366020801b0bf2102c201840928ae019414380a70eaa03643f8900f01cf05f400240d9850e0de452a933b0b423602053d1110fe2072c06c8bdc80cb010400d8d3300ca01ec2fc94570812100c20580a70eba13240c2911101ce1fc2053c16f1a2a0234487905f03ae029c03f84cf0dbe1d5427d40a78256137c805407f8aa61b14581860a80f700dc041861680cb010400d80650eaa1d741be807b006e020c96585ed0aae03ca03dc01b00ca1d740b78755008217e4488840b2b5a01ec9dc84a080f70d1c34840658246010400d806500f6025c145833100fd025e0208037010617c42f6833880ff048c03285f90516515c04b81850812102c09c80a7039501ee091814f00cb05bc096817d011a005c0ff836f03221854318401b803601ec03293cf06ea0c7c025830080cb0104032807b017e01fc0b384cb0eed059e020806500f602fc03f816702721b4c3bb86c12c61059e03d801b00824ee40b3831d06f606a46b3818482cf0104032807b017e00dc2d7877701be245a05fc6cd06fa000c079830480f7006c05f807b084d02fe00d804101be) (q (ReplayFast.packedGroup 6 0x11d486840378002000c3ea81410cb219a4828402b8c42005c00d800d0b2205bc2d587f1257e1e848f391f50d0e00141b593430206183c3ca8781012a554a003c633001a00040a886750eb611bc19685272222001c8df401b806e00ac246801b0f16188402380171366128c52381030082012c2a4807b07be019c211884d111a21ac44291e3007e0eec1158001257e113c33e866f0c721a4427c8497045e13d203dc00108ea020ca7a822324ba04da033c00121a9012e00082a32705011e0be8041829e00de00d800d006e123c3bb80030d5e04ac0c84037803600ac3c58621006e0eec2ec803f869e188404e40378f160de43a7817d1cc2005c6b788f48057268400dc791001a16442d486cf257a16543d0817d0f2a479c00b87812a9a47d4165934e801b00ac00685a913da1e42006c02b06ca0e04b7e87f323c60d0400d800d04ae17dc95f8331117900ae006838100560cc40938341001a0e040158331030a0d94b7e89f70fea04ac8f386931af61aec05c8da10c16257c34b8a252c4e01fa015c02b006e204c4fb4037801a006c1c08003050d00ae00d88bb0b55006e1c082a50b520cb416382a5070200341988126801b0e04213800d0992247415281db05d900361c0839d065a473c09040078cc60072000c03f02fa000401585ef007e0034003801b000a00dc020874f000649740a085b70c1501060068007006e010429985b9002e00ac2da823b085228ac3d04041801a16e400b802b007e18741d089d112b216d201bc007000a005c015803f021a0104ad28a470f261e74448861f23c600dcaaf87f112b21172020c007000a00ac01f801b03821c6415694a701e2115a01bc017021a001c002801b000208540e095a5148e21343c9860f0fbe5c4c2d5836b29dd00ae00d8001042a001c02080370282204c006803f1fe6085c770802b200a05f400b85c700ca0e040fc8189025e012c3d787b10fae4c94154807904d6011c938404b8b2e35bc0cd4041807e0034003817d05860ada01bc01b0b8e019401f8007000200dc21d821706f213a4242887303ba0104179813d24da056ca7a833b0fe218ccb8b4041800200dc01f8379000e006c2e38065001a13a424288730b0614f421d8b4b015a1b542bd9307066e51c4250849b0a0a538c28486350c1900fe003801b000200dc2e38427007e019402580410a7a13a40fb404b807e1d740038196807f001c213801b0002085c2f78003078a204c0a0807b20350036003801b0b8e000401b843b001a109c01f81850096000c137891d03ba0dfc13486330c5e02ac11e89628097006c0008215000e00340c2835b0ba200fc21380370eba437c8158695123900fe00d85c7000e0034213808524e2019c1ac8001042a00dc67e8185016e16044258997035a0ca40f881c90be10036003801b0002085410b85c706a617440be800d002e04c49388047078614fc2288095086d00360be801b0002085400383530ba20014802800d007e040c003817d002e012c523934f0c42105c3c9404b8036000410a835300960b5c15882b32e225b046f9800d007e040c00385d1006e16a4346808b0eaa093ca3982df0d81022e0be8017069a001c38c801b0002085410b96010e26115c44382e504921e4c0b0404b801a00fc081800702fa001400b801b000208541a985d10d0e38fc0258b270d1a405a025c17d002e003401f81030d0e38fc00382cd000a006c000821506a6174401b85c7071e40146d2868d0d3a033201fc01b0002085400383530ba2085c2e3822105b60d842749410801b006c0008215000e0d4c2e882170b8e204c006822105b60d84a08840507f6401400d8001042e199433588cf1b76051a006c17d002e006c0008215000e0d4c2e88103001a00fc3438e3f0e321a343498d85164e1e8c386878f1bf2012a01fc01b0002085400383530ba2040c409817d002e0af410b82d72e2200fc2f78713078a1acc03dcee107b60a2201fc0071026006c1779027007e012c80f86f32051012e0458782807f006c2e3806507fe001c4098001042a085c0fc8ee11fe6166c01581a10f624c9440380792aea013c816400d837e001e003800d000205f400b801b042a08b408182af06a60b5c3438e3f03b607fc000801b000e003410a82af06a60b5c2e3837503c200dc2c4869d03e1003600380010036076c006822921be348c48e400d800e0abc00d8001042a1d7438691d30309001e000801b03b6001c006891d21be000400d81db000e003448e81e1042e1d74389875b0bde0cc41e2964b26061acc77a83db21a50036000801b03c20854006835d016e16044cb8237018a359a006c185000f000400d81db042a05f400b8007011a0034025800d0002006c0ed8007011a171c032817d002e0dbc01f84e900f60434129860b2c72553203dca471c7e094c31085de807f023400d85c700ca0dbc00b8bab04aa0e82006c0010036076c003808d02fa005c2dc878306de0a4434981ff0036171c00081db042a0d549e7875516461a42003c00102fa005c1ba801b03b6171c01b843b042e001c38987070e9e00342dc8457020a1e2c1a480cf02460d7c2d488b306060cbc01f400d800205f400b80070e9e1c3400d81db001a0eec0ac88f4801b005c000801b042a0034025d28512f500361b780170916061c08783b90b6a0a6420882bf21b5) (ReplayFast.packedGroup 6 0xde4003800f001a0d64000812d055e012c348816d002a07a407480eb066a011c72c81b303261de468d895b0d0e37945788e3f0f4205dc1b78549091a0c342ee814c802b0abc007800706b2183c08880250c5a0054470404b8e7e1cec44f4041807e001c0068001008202dc07480e5000a34549468136800b001480e90050cda012a020c17d000e0cd401f8379001e011c0d981b100fe00549b782af000a4014020902480ff001c02381b306f20d641328239093201ee0be8001000a401481086692045011e007800706b2098c42588e1146500fe004800706b2000401f400f8012001c1ac8001001e00fe0d28d6d073e4754953400f801e06146a18006801f001c05d8335001200341ac8001007e0e9c023807b025a0abc1ba84070eaa022472c82e70d2201fc2d6800f045e13e48c891b508a63ee203fc0070176000423a81ad03d24c0c12c407b808e0024006803f074e048c0be80170282537403d87210a7a01fc0458067053a21b43c58759257e1e8c4f9878f00ee0552045c007017600242d681ad16c101fe00380bb066a15242a080d1257a1e944f992970ee6113c22c407b8caa1d5432182950a91011e01f812302fa005c00380bb066a011c0a0800300af0034003810b19f21e8495f8600808f003400383591ca60abc1ba8e551cb204140c78cf9032a1e843e6811d07760a740bd403f82fa001c023832f065208e402b8e611caa1d3c4ae803e80af001c02382390652003402b812d06323454a03875503da1b5c0c9889503665c4a02bc17d000a012c2d68475203a19b4802404b80024082023c17d000e02ec19a800906b2000412f8057036225dc01f837912da0b3c00283930e9e401481085ad0cda01f423a83fa808300043319020807f003432a8825000a4092004c00d000e0d640008009002200640ae823701520e349088057008225dc0be81ef027a005c01f8655104a042c002819520224004101904e807f00fc02080110032001c1ac8009071a015c0ae823712ee04f4054802b01220de416780df01c60fec450844e8083001c11b8359015248440ae8019002200342168623277a04f41438003037d00fe003823706b202a451382652422057400c8011001a4dbc01f842d0c464ef44ce813d050e000c4098645202100fe0068007046e02a4908801106b2099451d81f30056002400c838d00ae05740008977027a00fc16780df01c64dfc1fd846509b500fe0088019000e0d64004838d00ae057411b8977001a02a49088265147607cc01580c700020de41b6803781be4dfa015c007003702bc4aa400d8622001e00d807f02de022c3908377001a001c00b802b004a000401b80410156011c2d4818900960d4c2a08c07007e01ec08b839f06cd01ee1898d0d2a1100fe00d807f02de011c38c92bf0f461dc401b85a9009615040008007002e00340c48c0706a60104055803f01160ddc01580250d0e1a7435288f904660fdc349855712f221c42bd404780fe00dc00d816f000e005c015954d110a478c20a804b111a21ac52381031cca0254a978041000a000495f81750a8a1cd406387ed07be113c337863908a651cc146823d1a1a4caca739198808301040038017014216a2020c007003601fc0b78005002e00acaa681d3024a221201fc01b00fe05bc0068007002e00fc5938188807f00dc00d807f02de001c00b802b2a9a54bc44291e3257e2c9c39a4037803601fc0b7800d000e005c015878309b21c72006c007002e00340208037011e05442c8803f008e01ec237408f808200dc015801b000205bc1bb808b0e9e580400183211026050413e905320a240dc319866d143641041e783dd01d63c72020c01b00fe05bc020808b800e001400b802b0ff605dc3d087a723ce226caa694c308ad01fe003818480f7000c06b40418e9e000c32c4037800e005c015801b099205bc01b954d110a478c20a82a3257e151201bc5a905461502003c00d000e05f40a8400782fa00ac00d800d0002010431980070cea0dfc232807b0662000c29e86710eba192401b874720a646c41ef84c5098e111a03dc00d00560104003867500f6150c2c88527083611941968d7b111a206c219809b012a52ac019871b111e209c319868b0d5e120423f8da100fe090c045858f0cc60b1409a408b8056006c0008037144a0b8a03fc02b003644441708a250eb901ee0158527001a106c232832d1af6223440d8433295600cc435871b111e209c2c8868b054612ec3e0887d2476192431e863b00061abc23f8d992ae9010605c832d001a164438d801b0002010403d875b00061abc095825b0f7e070c03f85430226011c2fe872302820c6c80382431e8901fe00686af0b220a8c00d800108aa1efc0e190ee80f702e429b801b015600342c8802b000201ec2a184c9041617f404c80d5035a166203dc041001a006c02384270ce21b24001825b02821abc1df85b6808f0cb4006802b003628946d3846f089e0dcc44180c705ed010605c8537003602ac006859100021d7432494ed0a8600dc1ef87ed018e03548f0809908de17f44b7888523c64afca9d872306621aba01bc75d0002453a015c00d005605f4424815080571fc400d800d000200ac0a885a902de001425b84570fd200dc2bf80411c6e408486a81410cd6197c126853d252e44d48a4808f1eb90106334866707be)))) (q (q (ReplayFast.packedGroup 6 0x23c074808901164cac080939105264e14242801101aa4ac4009851d2d02009419a954f043e06ba080c06700120224045811d0242009451d8101077d0486092811d0241049608e91be8243470c3319110823b047432d8669222904768e0865f2219001e045800901d6001a05cd03107964102032c0650b8e170414680b904fd046e0398feb07de273a08ac0ad251502ce059838c820b0c740844031885600c207dc11501f503f608280fc822f142c309850b022e3c5c1e58f20822f142c1eb83e322c5045608b83eb0229045e08b83d3008a459208bc11722d9046688d913507ca44ca08bc3cd230d045607d83d907ca4582089c04902ba4862080c09b0201043e04d80650bda2d02085c48501a9041e099810707c61392083cf0307da4472080c08f048d011e080810707a6011a083d11b079a449a082c10507a601148704105a1d60f348714101a25244cc1e5911c81fb43b487b83cb21c903ee07d916b22c60f548bb40fb81f646141e791a081f70f2c1f0919081eb41cc1e59086800317ac00040f191ba0002073c4690001038e199800081c35c7400040d98a22000206bc4fd000103569d9800081a3250400040cf94a20002066c4950001032e69d8000819318ac00040c58e920002060c2c1000102fe1408000817b0c9400040b9915e000205bc5d5000102c64f58000815f23bc00040ad915a0002055cb01000102a64c28000814f134400040a38b0a0002050d71b00010276b858000813714e4000409989ce000204bc4f30001024e2788000812313b4000408f8a5a0002046c53b0001022e23c8000811311dc000407f88e6000203dc74d000101c62b2800080cf158c000405f8ab6000202bc5510001012e2a78000809314bc0004047808a4462020c54d000100fe9bb8822806b352440182068057060c0004027800214bc2e089272392194a00bc0010a5a26e200aca110001003e0bf8000801b158400040098abe0002003c001039e117c1f8400592d60006002817d002e0014006816f06ee00040048007001e16e422b8719258a0ab40e094a6801f0014006816f06ee000400480072b6616d413386d8801b0004004800f07761e2c47a800d02b2005a007c00f0002089a007c00502fa005c0008009000e08fc007800502fa005c1fc95a4801f18fc06485b4801b05f4002c001084e001c0c2811b006a0006000800d0006001c0028c7b001205442dc8d5d0d2500060038005001a31ec0c280b706ba000c007834b002a0dbc01386af2c9214d43d0817123ce040c6bd867502560004b1e942307ea01cc23a95ec804f001c002800d18f6003c1a58144802b001c002800d18f6061405b835d06fa002401380150489009e0038005001a31ec0c280b706ba0df42478015822a03040b1400f801a000c003800518f600242fe8d4f0c1500360028009001a005c0c2816f0456003c1b780270056182cb2487a10f4a479c3b98cff002a569c22f84751182191422d402b804e14aca9796ff0d2d009e00485b90f060a44349400f801e0014348853d001a06140b780091bf6083c353400f801a00140c2816f0d221b7c29e800706aa00240078013004e51c45a581391bf6030c9b789dc804f003c0818007001a00240098589000a06140b786910c721b7c29e822b0e420004013878307be019c1688493083200ac8a3866b140d00ae00681850206009c3c183df000200ac21a844f226900ae002816f12b5009e0068185002e00fc523400f801a00140c2816f001208ac00b800f257a03443d087a50f2a1dcc6aa86cf09ba0054a7a844e801f0034002818502de002411580170b7200fc472954c801b05f40028331000e02dc1ae815f001214d408d8171011a040c0068365053e0dc43f991e301ea0d1412b400d93aa58ec3574005800e08fc000800d000a1d740c290df229e14d40af835d016e19b40b88f61227603ac0718f1100563e8c10680270092031404380a30f0a1e1c3da877d1a8201e485783dd00de44c2002c009001a00140be80170312003c01fc009002e001c307861f002a02ec08089f30a660cd4115890b0c8a113c5224015801206aa007d54d148e221408691e3047500160a08813000e0d540009021200a05f403d85590cc6001423a902501d2058c51d89e8801b001c4ac80030282204c00480070002003411a837f001e408480286630cda409480e864d01c222ac621816a801f001c006823500060dfc13e814100e216240c2837f000e00241ae80b70182255c2918874801b000c137800d053e2672006c93b0e36002424787230bfa0d2c1364009800e350c0c28009002a00340038001001e04b41578375280e34543aa87090e061b1c3688d5109fe4abc946833501d2073a007c01502fa015c00b4009802a0034003812302fa041400b8cf90f4211c402b800f0012001c1ac82af13b6078cac08586802b0104091803f06f2001c007800d000205f400b801529ba011c025830f0e76017c9bf85490a82136c1b78cf90c3e1e84732821302e5017e000830f028214f49908721001e0024006800706b2039499e805f060e159c19a80fd01ee396432981070b19012e0238041002a050429e8379001a001c1ac80012c5a1d1c2e484c5098e073c07289e8808f010400a803f001a5374075800f001a00049bf85490d9e136a00ac17d002e0104091803f1cd2) (q (ReplayFast.packedGroup 6 0x41549e080c12411013606b809901160004771802d202e01d4224804d019640da045c0d708be0f8c045935f1dc5038e04980cd24c5035e06b90508133038c80b8099001603cc20180ea81e7038c06f8f89089640da04cc0e308be03cc04c935f011503ce80b840b01d5038e77183e3202e19ac82989bf01c603ae336905081c70ffc81b84491d42415206bc66d202d032e92e900280ff025c00580830bde01fa05ac9d1185d01fe00381c680eb026c04880ce8097023c05a843926a1010605b87f48053555c1b28e26802300440714023811a59ca008c01100520012008c1f9000e032c014802300221032011c1f900460104005402383f2012c003840b00920394961850d00e210742f184410046144c015862f0eae4ce418e83290212285c12f406f8256138201ec49f2cda054201bc59f1bd100a60fc80e3007a01bc01b80290ba60e52008c1f9002100a6071803d03f201bc01b8a35072a228420f851300fe07e492e9249251a02440e380d700ea020401440d780fe012403b869102de1d5a037c5c51142072c20e85e3277d00f6071803d01ca03ac071803d01ca01fc0e3403d81c60ffc2e2935f006e01fc02481f9007a008c8e486070c06035c037928d0d72155206bd35f0cf100f62d0859f01e100de0fc80e3006e01fc02485c50b46008c20e91c92afa4b0a01bc0e300fe07e407980f5006e217c01e80d727ca525c2898a1681eb261c0e3403781c601fc05d8441019222542be85d3006e0a32079c0e3080203ae048925d01d5035e03f80d681d7003410240e383f2032e008800a8187030c06580e3192612fc64d40cb800e023403d80ca81c7357419f879b1999030e00780c301c62aeca978c9881c7030c19f83651c2a2b3c3508cca8187325c6ae8cc88183025c05840b9881e045a033d0d100ce437a034ca1d0465012e2cf80f28043001c056401d82da04fcabd8608802b121400a4017812e002c060802b002e18e400e800f0042118c31282508043012c0108aeb093a2f02010d66d017235dc396401d8c7200840a8800f093e343c233801c802f3a8404b800b0bde023c03480c30102424400b84d68187025c00580071d4201a4071808f012e002c06085ef000e1704848849b01aa19dc1de943111ee08e403b81e70ca901a604b800b0b823a8406085e9000e144c06684850912121c3838023047203ac03480db018603d4036806f1392195411880fb204619ac80240fb88ca06da07ac513000e122407580e280d3001c076806901c503ae07280df087903a6072808107921ea2073c44908a63e7a06ecbb307e6302205cc52b0a4e2b5a052c08f012601c2050cf1d07de460204cd04107c24142045c0b9206d022604980a080ef026c048807080eb01242e5864e80c301dc030807507ae3ce203bd1ad231e0f74797407587aa0182008c0930022022c003805d811201d2020c0970bf10046008800d000e026404989bb014a03b2008c0990126037400396f3002203740038093001a026402080772de60454036805d01ca183c21c802509263fac4e7811b07c23c7206ec08b01ca001c09b4077801a00ac04b80990126135403b80dd01ce11541ef8b3481cf024c04b800700ee003424140dd801e03742fc800f000e43fc8d680e7054e07ac4998a6881bb001c87f82a701b901de04b80930bf2003404c807701d21154153910c81d3003c18a80dd91a238545a34077812e024c2fc802b000e135403b8b3501ce2cba03bc02b012e024c2fc800d013201dc18a8455192604ac79c846120a1029603181148117025c04985f8811302241e583e12255022688f83d5223101868cd83ef1e4d012eb36889c808b04a4557403ba7760dec08f4039805605440108a4680632f9c1538b0a80234e440f4400b8062004400580070096037c9af8088806300c401d801126be00c40058007022e037c7d783cd1f4d00c6008800b000e01141f68031022e500c76b403187a60114008800b01be4d7c7d240118016001c0e38011007201141f580df1f55004600381c70016200400381c70016037c7dc83e11f51002e0258007001603ec0318061002211349c291b507c245ea005c04b26be0184008800b0896458a005c00701fa012c04580a500c2004400583cb01ea07ec01886e88117018400880070b8a170407e8665232a0f2c8bd40618022011e003913280230044025403b800e04ca01cc00702310046003801100720462008c01100734d7c003804680230fac022800701f6018c226938522fd002e00380390076002c030804507d60f4c85b801121610186003800b21660f941e690bf217200462e280111111002e03090b300163bba030c04507da3bb201dc007009600ec99580fa8097001c0834039800e00e44f1803900960f84030932b2189018601c804b07c64d7c27b40318b3a0924018404b80724cac85a4039800e03ec08b80fd011603a485a92a90b8e085c02590830bea42240158039153e11041e880dd03aa01845c782a70b9d03a60458007022e03ec1e5803b2175022e003811701f642f401dc5c7042e012c2fa803b2b5d02267d48fb107963eca030cf711eca0f2c7b5404b80c24da200fc04924c6375c07b801e802302b4a0880a2800f022c004804b000e004494796f3014627fc2428705021d004607580670012022c10e4007800e003c075804b0012) (ReplayFast.packedGroup 6 0x6e00480930092003c00384a11346040c04a80bb2cda058429240138012024c5d580170c1e003cb6b80150f4214948f380bb25b21a1c4d440018036004c1b28001001a015c004802b036a009c351869d0eae1c84014807d0102037c0728685145d00a600b8007001216942ba860f004a1af405c864706d24a5c01f80dc804f012400780070942268c0518103012a140c56e400180260124003800900ee000400b80930112038c00286bd038e1a8c34e82d324ba0da410d94568027006c00b800f0012001c049802700ae00c4009802f014612142f084cd024649b431b81390986020402180ed145e031c059833d005100c601380090126001c05592630942039424388d9038d00be0048093001e001c009951d001e034c4b480270012024c00b800701060394ace92c3135203e4aab86050d0e16942f087f50c5e2b7462487db020a0b241818c78804f00240498049001e001c000807701c6004ca8e401b8012024c00388b706ca005c3078049001e231c3f987f523c6479c96c86871b0e05dca3289a30146031c0918045090e02ec0088a652b920e5a00bc0090126001c00481cb01ca071c35e809d0dee01248e4800f01e2498c38692a3178a1a7433f84c3002602bca8e4015825627da005c04d002a001c4e4801b002e002c00480df004e016402384ad214e04a40304027809a0054033801b002e009c01a800b0012001c7c28ffd00aa114c2df8053207a1eec40783b7094e12bc39d803b2689005600d8017004e00d4026800b0012001c031807d002a43448538fdb0b7e016c06f80e51f3e3d6c0298273010e00bc3dd84c1101e03bcab883b6802b03dc004807d267a4c0c00a802b07561b7c3ab401b804e0024003801b01063c1a00dc03100d6006c2e3804d123207d493980332daa019409f4033809a009c003935702723c1c07480088063006c00b8027009a00cc00480071392020c03e898b12522464839816f006e03840184037800e272406f894480630024003804d1392020c0338017004e00d4018804f0762167c01b81af025640ea027c00f15f2299412582491cca2d52018c4cf095e2be41528b3080370024003804d0819005e0268009000e10340318027006a017c0278017009a00cc0048007131606f406f80e506b2017403882f100361ea43ba8027006a07e402785a3076200ac026800701ee005403384af006101c62e089e880bb0d6414680852412486a027c01703f2009c01a800b0012001c839805d00fa037c072884b04c62a7c1d8804f046a097c18e85b104ba4994a2682fb144250c415c404f83f2001c48c892721a207ec22140178056009c0058007009e1cc4783801701be039a00bc1f90012001c7839139010248a491581bb002216cc00b93c2809f07e40138035000e01c4027812300ce0a8c14e8b9916ca023403d837f001e2e5c5ca85252a5e17745b892e9226a040c3a04035800e00d2027c071009a019c00389c90002013c1518b99172201ec5ca84df226501c600382a721a1019607f80d480c7013401640618b7e146202ec0071e0d013e070804d804e001c006803580023cba019c009000e05740ad87a91a2100b600380b8804f01cc00380b90043024c004400b800e449a004c00b001a0022000c033000e0334026803300160084000800701be100c9f980e50106009c016844b009d009e00380330016008420191a71882009a010c007004244ea019c0df00ba0024205808100fa020c00380e5013e00d48d691751f6e3ddc0198425085e46c403088090b25018600391ad21fe1ef43b68d412866430c83985a714762762019c0870066163c00390ff07ce201440487890eda41944f79433047e46c4a749072806b112c01a8fbe80bb0024200840b000e463c87a866d2335013602680d4809f463c7b7842b22d1013605693b8804f0134013814b009e002402e80611e5e463c06f8fb708a646cc20680df1eee00240009175005a10bc75091b080c30024013814b00ba013c4df80df00420004232802c80bb0364004802b01063cbc232800519250136013814b009e04a406c800f001201340418f2f01da3c9c0638449011e477c0a48071011a2b7a026c04f009a44ea027c0e501b6271c793404d86ca0364007802b00ba01344b4804e80bb0d941a0804f870e1fcc8f18d87089644c2026c027009e013457c8b910a4a0524153813a809f009c027805d17ce2e446c1833519460314521405d80ba2a3c532829b0cf501761b28343029250ac063803117b9013e62d804506ca55045ec404d86b2141c62d8045108231e2016c0d90056009c0db8bdd005a2d1c64980c305360a8461d8bfb0a0e2e92016c12b004d008606f802d004200d63368f9a80430084016844b0cda43d2016c0211f7e112c8cd402180120ff42018398801300840048063000e0452010c00b012e001c004802100ba037c2f680648013002c004802d006a175c03080ad077d00d6016803507d20fbc8ba40358bae01842e58f2f0cc23cf2016c0351e5e09e401a802d1e7100d601a804d235900d601a804d805a148201ac3e30141009e01380072081009e0139030805b02b4b79402788be035c04c84250116405c0008ee3005a01340fc85ef137e0ffc81b804f089200d403c90551fee1dec0e887b52006351c1358026809b405c06b80990cd6414c024845f009a))) (q (ReplayFast.packedGroup 5 0x2c81c8141078e0594011401b8836006a00bc01f002e023400880010056002464980910006325c0a8952f184a003405b87a1257a4afc5f28c59010a1a4401c810300d1007e008841b0056054400dc3510e3614a4004808f012635ec43f8885020649ac41440178022006c00f8016804f1904a6191e10836119444c80270301009620d892c803f0044000802b02a21d5c05f8c9b10fe040c08680d10169006e0088007015a005e000802b1926328c4e88150802b00ac00180a900f601bc49b40118022005400880170686555c3f991e300361214004809101360d9400092bf02ee0c8c639401b8686555c3fa87950012004404888b50206042a00bc017002200ac002c0070009005e008800300360a9c03f8016803700441a195c50fea02dc00880030686006c000879b19b1006e1a195c50fea1e541b280031a7e260445a8c550206034200bc0151a7e2d7a00ac3430082555a008c0110686385469f8365000233345248ce480230d941a195570fe6004438d818b00a100461a195570ff221ac3fa879500023854008837d015202341b28ce11996340448d8981116a2ecc04a8c4902060d6450c8085066a0abc16e8e5916aa30240d9881f0c720632008c3431c2a555c3f991e300224afc63c40118686555c3fa80011c2a0d943b78a1f14922e9467c8c3a801b002400380a4800b1d5c0564001800200ac0a880050012024c5d5400580120034048801b011a1c8400780010056054400280170c1e009402480070146121448585a50226106430283a30af602bc4ff80a708d62d8400f83af0d222a6c0768639259a031c0b48884801b006c0078001005600445608151000a005c30780250012001c55e8015001a00a443b888511f21ca49668aa9067a00f454d93bd022202ec06481b508da08dc3d486bc80530004007802b00222b040a88015001a2af426f89bd000a005c30791e3105623cc0ba830b0e52222c3c78027097211f48ff9262804f0ebc225800a802b005400dc00f000200ac0088ac1009200240038ac50eae506c03b8abc80230014000802b02a2005c3078049001e001c04b80b1158a544444292cd15361a8c00840058d0e0014008c097000200ac007800928ca286c243801114bd001634380010056003c00b860f004a012400480071582024c04494651346028c02b851501ca02ec0258abd137a00140e3806d09be36ec19540158012023404980ce8027003c1c58a01053e2a940428a94800300040098009002e003cb6b80151aba1e848f187950fe6243400d8907017618a405e80ab0a26040c28b802716ba314c04181a50d3a0892013c0090126012450d90911641) (q (ReplayFast.packedGroup 4 0x2aec0028027158900160038001001e00ac0018abb000a2a6c0a895eb110a478c927800908ca4afc0058aa9075e0042004c007001e00ac0018021001900160048093000a003c00180070056003600a8ac1157a137c01580070002000c00789bd157611940114005801e000c003802b00022aec0a886cf08ca2a240058085075e1494a69888523c6493c95f80251a1605e2001c0070002003c002800d0006004c00b8ad7133e01fc53640178ea2004a002c005001b005c0094005805600340024013800e003c006800115aa009c575400d800e003c006801915ba3854b6b966d23c61fcc0094019801a005e0038001001e231c3f987f523c6479c4d589d28023342c012400d800e003c00686730a4a231c009400d8fe6478c0048091011a0d94003800f257e05dc0bc8123162d001e0038001002e04ac008802b003e12dc64d4007802200ac0a880010012001c04780930162006c64b8017011a004401584a702a2006c006800901260004095800709be00640a08c5906561cec4d74019802e129c000812b0012024c26f801100560544046800d2a5e006c612837d00521ceca03808d0012024c0478017094e1c84000802d00fa03949a6801d013e0064244945a805b005c2538165005900a6011808d000e1d2c19583c703be037c0164023800e) (ReplayFast.packedGroup 0 0xe0004007802b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40518 : (runProg 6 (evenMask 217) (s40518,get4 s40518 0) p40518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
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
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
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
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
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
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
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
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s40518 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,Z7328,(R u1 Z7 1)⟩,⟨Z995,Z4580,Z995,Z995⟩,⟨Z1853,(R Z5557 u126 126),Z1853,Z1853⟩,⟨Z2705,(R (R (R Z6451 u28 28) u88 88) u92 92),Z2705,Z2705⟩⟩,⟨⟨(R u72 Z180 72),Z3866,(R Z7522 u98 98),(R u72 Z180 72)⟩,⟨Z1172,(R Z5100 u126 126),Z1172,Z1172⟩,⟨(R u45 Z2096 45),Z5701,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2933 113),Z6588,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z455,Z4276,(R Z7667 u88 88),Z455⟩,⟨(R Z1408 u92 92),Z5327,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2313 109),(R Z5982 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z6828 u64 64) u88 88),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z819 80),Z4435,(R (R Z7758 u64 64) u98 98),(R u80 Z819 80)⟩,⟨Z1606,Z5443,Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z6154,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3357,Z7055,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R (R Z7347 u28 28) u92 92),(R u65 Z32 65)⟩,⟨(R Z1039 u92 92),Z4618,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1917 109),(R Z5596 u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2749 56),(R Z6486 u88 88),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z267,Z3938,(R Z7575 u88 88),Z267⟩,⟨Z1212,Z5122,Z1212,Z1212⟩,⟨(R u106 (R Z2186 u98 98) 106),(R Z5741 u126 126),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z2987,Z6630,Z2987,Z2987⟩⟩,⟨⟨(R Z506 u76 76),Z4326,(R (R (R Z7692 u28 28) u92 92) u98 98),(R Z506 u76 76)⟩,⟨(R u93 Z1486 93),(R Z5350 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z6014,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6849,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z907,Z4470,Z7797,Z907⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5471 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z6242,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3462,(R (R Z7124 u28 28) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R Z7376 u64 64),(R u65 Z67 65)⟩,⟨Z1096,(R Z4704 u126 126),Z1096,Z1096⟩,⟨(R Z1973 u98 98),(R Z5623 u126 126),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z6520 u28 28) u92 92),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z292,Z4150,Z7608,Z292⟩,⟨Z1317,Z5145,Z1317,Z1317⟩,⟨Z2223,(R Z5786 u126 126),Z2223,Z2223⟩,⟨Z3025,Z6676,Z3025,Z3025⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4366,(R (R Z7715 u28 28) u92 92),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1502 29),Z5379,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R (R Z6058 u28 28) u92 92),Z2435,Z2435⟩,⟨Z3254,(R (R Z6906 u28 28) u92 92),Z3254,Z3254⟩⟩,⟨⟨Z936,Z4513,(R Z7839 u64 64),Z936⟩,⟨(R Z1813 u103 103),(R Z5508 u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2602 113),Z6350,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3515,(R Z7169 u64 64),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3801,(R Z7503 u88 88),(R u65 Z117 65)⟩,⟨(R Z1143 u88 88),Z5078,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z2031 39),(R Z5661 u126 126),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u56 Z2846 56),(R Z6554 u98 98),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4181 u126 126),(R (R Z7643 u88 88) u98 98),(R u72 Z386 72)⟩,⟨Z1360,Z5184,Z1360,Z1360⟩,⟨(R u12 Z2260 12),(R Z5860 u126 126),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3045,(R (R Z6768 u28 28) u92 92),Z3045,Z3045⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4403,(R Z7733 u98 98),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),Z5418,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2480 80),Z6106,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3318,(R (R (R Z6991 u28 28) u64 64) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z970,(R Z4546 u126 126),Z970,Z970⟩,⟨Z1830,Z5531,Z1830,Z1830⟩,⟨Z2652,(R (R Z6406 u28 28) u92 92),Z2652,Z2652⟩,⟨Z3574,(R (R Z7244 u28 28) u92 92),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7335 u88 88),(R u65 Z20 65)⟩,⟨Z1002,Z4586,Z1002,Z1002⟩,⟨Z1863,(R Z5575 u126 126),Z1863,Z1863⟩,⟨(R u113 Z2719 113),(R Z6458 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,Z7533,(R u1 Z200 1)⟩,⟨(R Z1195 u88 88),Z5104,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5711,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2947,(R Z6600 u64 64),Z2947,Z2947⟩⟩,⟨⟨Z465,Z4294,(R Z7673 u88 88),Z465⟩,⟨Z1412,Z5331,Z1412,Z1412⟩,⟨(R u109 Z2317 109),(R Z5990 u98 98),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3084,(R (R Z6832 u28 28) u92 92),Z3084,Z3084⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4449,Z7771,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5452 u126 126),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6168 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3375,(R Z7067 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3706,(R (R Z7351 u28 28) u92 92),(R u1 Z37 1)⟩,⟨(R u29 Z1044 29),Z4676,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,Z5603,Z1936,Z1936⟩,⟨Z2770,(R (R (R Z6496 u28 28) u92 92) u98 98),Z2770,Z2770⟩⟩,⟨⟨(R u72 Z276 72),Z4130,(R (R Z7582 u28 28) u92 92),(R u72 Z276 72)⟩,⟨(R Z1222 u8 8),Z5127,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2191,Z5746,Z2191,Z2191⟩,⟨Z2999,Z6648,Z2999,Z2999⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4336,(R (R Z7698 u28 28) u92 92),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1490 93),Z5358,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),Z6024,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3180 u64 64),Z6856,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z922,Z4491,Z7803,Z922⟩,⟨Z1735,Z5478,Z1735,Z1735⟩,⟨(R u113 Z2557 113),(R (R Z6252 u28 28) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3467,(R Z7130 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,Z7381,(R u1 Z89 1)⟩,⟨Z1107,(R Z4722 u126 126),Z1107,Z1107⟩,⟨(R u39 Z1983 39),(R Z5641 u126 126),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u39 Z2807 39),(R (R (R Z6530 u28 28) u64 64) u92 92),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u15 Z314 15),Z4155,(R Z7629 u64 64),(R u15 Z314 15)⟩,⟨(R Z1330 u28 28),Z5152,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2236,Z5804,Z2236,Z2236⟩,⟨Z3030,Z6694,Z3030,Z3030⟩⟩,⟨⟨(R u12 Z569 12),Z4374,(R (R Z7719 u28 28) u92 92),(R u12 Z569 12)⟩,⟨(R u29 Z1506 29),Z5385,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6070,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3261,(R (R Z6948 u28 28) u92 92),Z3261,Z3261⟩⟩,⟨⟨Z944,Z4519,Z944,Z944⟩,⟨Z1818,Z5515,Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R (R Z6360 u28 28) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3531,(R Z7203 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3827,(R Z7508 u88 88),(R u65 Z127 65)⟩,⟨(R Z1147 u88 88),Z5085,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z5670 u126 126),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u56 Z2853 56),(R Z6562 u98 98),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4186,(R (R (R Z7651 u64 64) u88 88) u98 98),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1380,Z5191,Z1380,Z1380⟩,⟨(R u106 Z2270 106),Z5867,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3049,(R Z6805 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R u80 Z708 80),(R Z4414 u126 126),(R (R Z7740 u64 64) u98 98),(R u80 Z708 80)⟩,⟨(R u29 Z1564 29),Z5426,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),(R Z6122 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3325,Z7001,Z3325,Z3325⟩⟩,⟨⟨Z980,Z4551,Z980,Z980⟩,⟨Z1834,Z5537,Z1834,Z1834⟩,⟨Z2668,Z6414,Z2668,Z2668⟩,⟨Z3591,Z7265,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R Z7339 u88 88),(R u65 Z24 65)⟩,⟨(R Z1014 u28 28),Z4602,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1867 u98 98),Z5580,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u56 Z2736 56),(R Z6466 u88 88),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,Z7553,(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),Z5110,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2165 106),Z5716,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2961,Z6608,Z2961,Z2961⟩⟩,⟨⟨Z476,(R Z4306 u126 126),(R (R Z7681 u64 64) u88 88),Z476⟩,⟨(R u29 Z1472 29),Z5339,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),Z5998,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3092,(R (R (R Z6838 u28 28) u64 64) u92 92),Z3092,Z3092⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4458,Z7776,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1648 80),Z5458,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2526 49),(R (R Z6192 u28 28) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3439,Z7099,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3721,(R (R Z7361 u64 64) u98 98),(R u1 Z41 1)⟩,⟨(R u29 Z1057 29),(R Z4688 u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1945,Z5611,Z1945,Z1945⟩,⟨(R Z2783 u120 120),(R (R Z6504 u28 28) u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z284 72),Z4138,(R Z7588 u98 98),(R u72 Z284 72)⟩,⟨(R u93 Z1286 93),Z5133,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2203,Z5756,Z2203,Z2203⟩,⟨Z3006,Z6656,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z524 15),Z4349,(R (R (R Z7704 u28 28) u64 64) u92 92),(R u15 Z524 15)⟩,⟨(R u93 Z1494 93),Z5367,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z6032,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3211,Z6863,Z3211,Z3211⟩⟩,⟨⟨Z926,Z4495,(R Z7811 u64 64),Z926⟩,⟨(R u39 Z1770 39),Z5496,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2578 49),Z6270,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3495,Z7138,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,(R Z7387 u64 64),(R u1 Z99 1)⟩,⟨Z1117,(R Z4730 u126 126),Z1117,Z1117⟩,⟨(R u39 Z1993 39),Z5646,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2835 u120 120),(R Z6538 u98 98),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4168,(R (R (R Z7635 u28 28) u88 88) u92 92),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1352,Z5160,Z1352,Z1352⟩,⟨Z2240,(R Z5809 u126 126),Z2240,Z2240⟩,⟨Z3034,(R Z6719 u88 88),Z3034,Z3034⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4382,(R (R Z7723 u28 28) u92 92),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1510 29),Z5403,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2471 80),Z6082,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3300,(R Z6959 u88 88),Z3300,Z3300⟩⟩,⟨⟨Z955,Z4532,Z955,Z955⟩,⟨Z1822,Z5520,Z1822,Z1822⟩,⟨(R u113 Z2616 113),Z6374,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3542,(R Z7232 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z139,Z3854,(R (R Z7513 u28 28) u92 92),Z139⟩,⟨Z1152,Z5089,Z1152,Z1152⟩,⟨(R u56 Z2047 56),Z5677,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u56 Z2862 56) u64 64),Z6572,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4256,(R Z7655 u88 88),(R u1 Z408 1)⟩,⟨(R Z1385 u28 28),Z5315,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u106 Z2279 106),Z5956,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3054,Z6811,Z3054,Z3054⟩⟩,⟨⟨Z722,Z4420,(R Z7744 u98 98),Z722⟩,⟨(R u29 Z1568 29),Z5432,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),(R Z6130 u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3333,Z7009,Z3333,Z3333⟩⟩,⟨⟨Z984,Z4567,Z984,Z984⟩,⟨Z1838,Z5545,Z1838,Z1838⟩,⟨(R Z2675 u120 120),Z6428,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3613,(R Z7308 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R (R (R Z7343 u28 28) u92 92) u98 98),(R u65 Z28 65)⟩,⟨Z1031,Z4612,Z1031,Z1031⟩,⟨Z1871,Z5587,Z1871,Z1871⟩,⟨(R u56 Z2745 56),(R Z6474 u88 88),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z256,Z3884,Z7564,Z256⟩,⟨(R u56 Z1205 56),Z5115,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u106 Z2178 106),(R Z5723 u126 126),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 Z2975 106),Z6616,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z502,Z4316,(R (R (R Z7688 u28 28) u92 92) u98 98),Z502⟩,⟨(R u29 Z1477 29),Z5343,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),Z6006,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3102 u92 92),(R Z6842 u98 98),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z894,(R Z4464 u126 126),Z7782,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5463,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z6210,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3455,(R Z7113 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,Z7370,(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),Z4699,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1960,Z5616,Z1960,Z1960⟩,⟨Z2787,(R (R Z6512 u28 28) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z288 72),Z4144,Z7597,(R u72 Z288 72)⟩,⟨(R u93 Z1299 93),Z5138,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2211 u47 47),Z5778,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3012,Z6668,Z3012,Z3012⟩⟩,⟨⟨Z554,Z4358,(R (R Z7708 u28 28) u92 92),Z554⟩,⟨(R u93 Z1498 93),Z5372,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z6050,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3237 u47 47),(R Z6873 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z931,(R Z4507 u126 126),(R Z7826 u64 64),Z931⟩,⟨Z1799,(R Z5501 u126 126),Z1799,Z1799⟩,⟨(R u49 Z2588 49),Z6288,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3501,Z7152,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R (R Z7490 u28 28) u92 92),(R u1 Z103 1)⟩,⟨Z1128,Z5074,Z1128,Z1128⟩,⟨(R (R u39 Z2001 39) u47 47),Z5654,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R Z2839 u103 103),(R Z6546 u98 98),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z380 72),Z4172,(R (R (R Z7639 u28 28) u88 88) u92 92),(R u72 Z380 72)⟩,⟨(R Z1356 u92 92),Z5178,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2248,(R Z5816 u126 126),Z2248,Z2248⟩,⟨Z3041,Z6740,Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4388,(R (R (R Z7729 u28 28) u64 64) u92 92),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5410 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2476 80),Z6092,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3313 u126 126),(R (R Z6981 u64 64) u88 88),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨Z962,Z4536,Z962,Z962⟩,⟨Z1826,Z5526,Z1826,Z1826⟩,⟨(R u56 Z2639 56),Z6384,(R u56 Z2639 56),(R u56 Z2639 56)⟩,⟨Z3563,(R (R Z7239 u28 28) u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3859,(R (R Z7517 u28 28) u92 92),(R Z164 u8 8)⟩,⟨Z1160,Z5093,Z1160,Z1160⟩,⟨(R u72 Z2074 72),(R Z5696 u126 126),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u49 Z2895 49),Z6580,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4262,(R Z7661 u88 88),(R u65 Z440 65)⟩,⟨Z1403,Z5321,Z1403,Z1403⟩,⟨(R Z2293 u76 76),Z5968,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3073 u64 64),(R Z6820 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4428,(R Z7749 u98 98),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1583 93),Z5438,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),Z6142,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3341,Z7017,Z3341,Z3341⟩⟩,⟨⟨Z989,Z4571,Z989,Z989⟩,⟨Z1849,Z5550,Z1849,Z1849⟩,⟨(R Z2679 u120 120),Z6442,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3617,(R Z7320 u88 88),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R Z7331 u64 64),(R u1 Z8 1)⟩,⟨Z996,(R Z4582 u126 126),Z996,Z996⟩,⟨Z1854,Z5558,Z1854,Z1854⟩,⟨(R u113 Z2708 113),(R (R (R Z6452 u28 28) u88 88) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3868,(R Z7524 u98 98),(R u72 Z186 72)⟩,⟨Z1173,Z5101,Z1173,Z1173⟩,⟨(R Z2107 u42 42),(R Z5705 u126 126),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2934 113),Z6590,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,Z4277,(R Z7668 u88 88),Z459⟩,⟨(R Z1409 u92 92),Z5328,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2314 109),(R Z5984 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3079,(R (R (R Z6829 u28 28) u92 92) u98 98),Z3079,Z3079⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4436,(R (R Z7762 u64 64) u98 98),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5445,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2517 113),Z6156,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3359,(R Z7056 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R (R Z7348 u28 28) u92 92),(R u65 Z34 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4619,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z1920 u103 103),Z5598,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2750 56),(R Z6488 u88 88),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z268 u8 8),Z3950,(R (R Z7577 u64 64) u88 88),(R Z268 u8 8)⟩,⟨(R u56 Z1214 56),Z5124,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5742,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u106 Z2988 106),Z6632,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z512,Z4329,(R (R (R Z7693 u28 28) u92 92) u98 98),Z512⟩,⟨(R u93 Z1487 93),Z5351,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2332 45),Z6016,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6850,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z908,Z4471,Z7798,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5472,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6246 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3463,(R (R (R Z7127 u28 28) u64 64) u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,Z7377,(R u65 Z69 65)⟩,⟨Z1098,Z4706,Z1098,Z1098⟩,⟨Z1974,Z5624,Z1974,Z1974⟩,⟨(R u56 Z2796 56),(R (R Z6524 u28 28) u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z293,Z4151,(R Z7611 u64 64),Z293⟩,⟨Z1327,(R Z5146 u126 126),Z1327,Z1327⟩,⟨Z2224,Z5787,Z2224,Z2224⟩,⟨Z3026,Z6680,Z3026,Z3026⟩⟩,⟨⟨(R Z562 u76 76),Z4369,(R (R Z7716 u28 28) u92 92),(R Z562 u76 76)⟩,⟨(R u29 Z1503 29),(R Z5380 u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z6060 u28 28) u92 92),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3258,(R (R Z6921 u28 28) u92 92),Z3258,Z3258⟩⟩,⟨⟨Z941,Z4515,(R Z7845 u64 64),Z941⟩,⟨(R Z1814 u103 103),Z5509,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2603 113),(R Z6354 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3517,Z7174,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3806,(R Z7505 u88 88),(R u65 Z118 65)⟩,⟨(R Z1144 u88 88),Z5079,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z2032 39),Z5662,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 Z2847 56),(R Z6556 u98 98),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4182 u126 126),(R (R Z7644 u88 88) u98 98),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1375,(R Z5185 u126 126),Z1375,Z1375⟩,⟨(R u12 Z2261 12),Z5861,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3046,(R Z6778 u64 64),Z3046,Z3046⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4404,(R Z7734 u98 98),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),Z5419,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2481 80),Z6114,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3319,(R Z6993 u98 98),Z3319,Z3319⟩⟩,⟨⟨Z971,(R Z4547 u126 126),Z971,Z971⟩,⟨Z1831,Z5532,Z1831,Z1831⟩,⟨Z2662,(R (R Z6408 u28 28) u92 92),Z2662,Z2662⟩,⟨Z3575,(R (R Z7246 u28 28) u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7336 u88 88),(R u65 Z21 65)⟩,⟨Z1005,Z4588,Z1005,Z1005⟩,⟨Z1864,Z5576,Z1864,Z1864⟩,⟨(R u113 Z2720 113),(R Z6460 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3876,Z7534,(R u1 Z201 1)⟩,⟨(R Z1196 u88 88),Z5105,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2121 109),Z5712,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2950,Z6602,Z2950,Z2950⟩⟩,⟨⟨(R u12 Z470 12),Z4295,(R Z7674 u88 88),(R u12 Z470 12)⟩,⟨(R u29 Z1468 29),Z5334,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R Z5992 u98 98),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3086,(R (R Z6833 u28 28) u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4450,Z7772,(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5453,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2522,Z6178,Z2522,Z2522⟩,⟨Z3432,(R Z7083 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R (R (R Z7352 u28 28) u64 64) u92 92),(R u1 Z38 1)⟩,⟨(R u29 Z1050 29),Z4684,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1937,Z5605,Z1937,Z1937⟩,⟨Z2779,(R (R Z6498 u28 28) u92 92),Z2779,Z2779⟩⟩,⟨⟨(R u72 Z277 72),Z4132,(R (R Z7583 u28 28) u92 92),(R u72 Z277 72)⟩,⟨Z1254,Z5128,Z1254,Z1254⟩,⟨Z2197,(R Z5750 u126 126),Z2197,Z2197⟩,⟨Z3000,(R Z6650 u64 64),Z3000,Z3000⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4346,(R (R Z7699 u28 28) u92 92),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1491 93),(R Z5361 u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2339 45),(R Z6026 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3181 u64 64),Z6857,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z923,Z4492,Z7804,Z923⟩,⟨(R Z1736 u42 42),(R Z5479 u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2575,(R Z6254 u98 98),Z2575,Z2575⟩,⟨Z3488,(R Z7131 u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R Z7382 u64 64),(R u1 Z90 1)⟩,⟨Z1108,(R Z4723 u126 126),Z1108,Z1108⟩,⟨(R u39 Z1984 39),Z5642,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2828,(R (R (R Z6532 u28 28) u64 64) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4156,Z7630,(R u39 (R u15 Z315 15) 39)⟩,⟨Z1341,(R Z5155 u126 126),Z1341,Z1341⟩,⟨Z2237,(R Z5805 u126 126),Z2237,Z2237⟩,⟨Z3031,Z6696,Z3031,Z3031⟩⟩,⟨⟨(R u12 Z574 12),Z4378,(R (R Z7720 u28 28) u92 92),(R u12 Z574 12)⟩,⟨(R u29 Z1507 29),Z5387,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6074,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3263,Z6950,Z3263,Z3263⟩⟩,⟨⟨Z946,Z4520,Z946,Z946⟩,⟨Z1819,Z5516,Z1819,Z1819⟩,⟨(R u113 Z2613 113),(R Z6362 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3536,(R (R Z7216 u28 28) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R Z7509 u88 88),(R u65 Z128 65)⟩,⟨Z1148,(R Z5086 u126 126),Z1148,Z1148⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5671,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 Z2856 56),(R (R Z6566 u64 64) u98 98),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4187,(R Z7652 u88 88),(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1381 u28 28),(R Z5192 u126 126),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u106 Z2271 106),(R Z5868 u126 126),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3050,(R (R Z6807 u28 28) u92 92),Z3050,Z3050⟩⟩,⟨⟨(R u80 Z709 80),(R Z4415 u126 126),(R Z7741 u98 98),(R u80 Z709 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5429 u126 126),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2505 49),(R Z6124 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3327,Z7002,Z3327,Z3327⟩⟩,⟨⟨Z981,Z4552,Z981,Z981⟩,⟨Z1835,Z5539,Z1835,Z1835⟩,⟨Z2669,Z6418,Z2669,Z2669⟩,⟨Z3593,(R Z7271 u64 64),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3653,(R Z7340 u88 88),(R u65 Z25 65)⟩,⟨Z1018,Z4603,Z1018,Z1018⟩,⟨(R Z1868 u98 98),(R Z5584 u126 126),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u56 Z2737 56),(R Z6468 u88 88),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z244,Z3880,(R Z7556 u64 64),Z244⟩,⟨Z1200,Z5112,Z1200,Z1200⟩,⟨(R u106 Z2166 106),Z5719,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2964,Z6610,Z2964,Z2964⟩⟩,⟨⟨Z491,(R Z4308 u126 126),(R Z7682 u88 88),Z491⟩,⟨(R u29 Z1473 29),Z5340,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z6000,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3095,(R Z6839 u98 98),Z3095,Z3095⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4461 u126 126),Z7777,(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5459,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2527 49),(R Z6194 u98 98),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3451,Z7103,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,Z7362,(R u1 Z42 1)⟩,⟨Z1065,Z4691,Z1065,Z1065⟩,⟨Z1948,Z5612,Z1948,Z1948⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z6506 u28 28) u92 92),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z285 72),Z4139,(R Z7589 u98 98),(R u72 Z285 72)⟩,⟨(R u93 Z1287 93),Z5135,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2205,Z5774,Z2205,Z2205⟩,⟨Z3007,Z6658,Z3007,Z3007⟩⟩,⟨⟨(R u15 Z525 15),Z4350,(R (R Z7705 u28 28) u92 92),(R u15 Z525 15)⟩,⟨(R u93 Z1495 93),Z5368,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6038,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6864,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z927,Z4496,(R Z7814 u64 64),Z927⟩,⟨(R u39 Z1782 39),(R Z5497 u126 126),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2579 49),Z6278,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3496,Z7145,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R Z7391 u64 64),(R u1 Z100 1)⟩,⟨Z1118,(R Z4731 u126 126),Z1118,Z1118⟩,⟨(R u39 Z1996 39),(R Z5650 u126 126),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6540 u98 98),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z329 72),Z4169,(R (R (R Z7636 u28 28) u88 88) u92 92),(R u72 Z329 72)⟩,⟨Z1353,Z5162,Z1353,Z1353⟩,⟨Z2241,Z5810,Z2241,Z2241⟩,⟨Z3035,(R Z6721 u98 98),Z3035,Z3035⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4383,(R (R Z7724 u28 28) u92 92),(R (R u12 Z589 12) u28 28)⟩,⟨(R u93 Z1527 93),Z5405,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2472,Z6084,Z2472,Z2472⟩,⟨Z3309,(R Z6973 u88 88),Z3309,Z3309⟩⟩,⟨⟨Z957,Z4533,Z957,Z957⟩,⟨Z1823,Z5521,Z1823,Z1823⟩,⟨(R u113 Z2617 113),Z6378,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3543,(R Z7233 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z141,Z3855,(R (R Z7514 u28 28) u92 92),Z141⟩,⟨Z1154,Z5090,Z1154,Z1154⟩,⟨Z2067,(R Z5678 u126 126),Z2067,Z2067⟩,⟨(R (R u56 Z2864 56) u64 64),Z6574,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u1 Z415 1),Z4257,(R Z7658 u88 88),(R u1 Z415 1)⟩,⟨Z1400,Z5316,Z1400,Z1400⟩,⟨(R u106 Z2280 106),Z5958,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3055,Z6815,Z3055,Z3055⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4421,(R Z7746 u98 98),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5433,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2509 113),Z6134,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3335,Z7010,Z3335,Z3335⟩⟩,⟨⟨Z985,Z4568,Z985,Z985⟩,⟨Z1839,Z5546,Z1839,Z1839⟩,⟨(R Z2676 u120 120),Z6430,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3614,(R (R Z7309 u28 28) u92 92),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3675,(R (R Z7344 u28 28) u92 92),(R u65 Z29 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4614 u126 126),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5589,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2746 56),(R Z6476 u88 88),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z257,Z3885,(R (R (R Z7567 u28 28) u88 88) u92 92),Z257⟩,⟨Z1206,Z5116,Z1206,Z1206⟩,⟨(R u106 (R Z2183 u98 98) 106),Z5724,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨Z2976,Z6622,Z2976,Z2976⟩⟩,⟨⟨(R u106 Z503 106),Z4318,(R (R (R Z7689 u28 28) u92 92) u98 98),(R u106 Z503 106)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5346,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2326 109),Z6008,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6843 u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z904,Z4466,(R Z7786 u64 64),Z904⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5464,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),Z6218,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3456,(R (R Z7117 u64 64) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,Z7372,(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),Z4700,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1966,Z5619,Z1966,Z1966⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R Z6514 u28 28) u92 92),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u72 Z289 72),Z4146,Z7598,(R u72 Z289 72)⟩,⟨Z1304,Z5139,Z1304,Z1304⟩,⟨(R Z2212 u47 47),Z5780,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3018,(R Z6670 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z558,(R Z4362 u126 126),(R (R (R Z7711 u28 28) u64 64) u92 92),Z558⟩,⟨(R u93 Z1499 93),Z5373,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),Z6052,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3242,(R Z6877 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z932,(R Z4508 u126 126),(R Z7832 u64 64),Z932⟩,⟨Z1800,Z5502,Z1800,Z1800⟩,⟨(R u49 Z2589 49),(R Z6290 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3505,Z7154,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,Z7494,(R u1 Z104 1)⟩,⟨Z1139,Z5075,Z1139,Z1139⟩,⟨(R (R u39 Z2002 39) u47 47),Z5657,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u56 Z2841 56),(R Z6548 u98 98),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4178,(R (R (R Z7640 u28 28) u88 88) u92 92),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1357 u92 92),Z5180,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u12 Z2249 12),Z5854,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3042,(R Z6747 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4399,(R (R Z7730 u28 28) u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),Z5411,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2477 80),Z6094,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z6984 u28 28) u92 92),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z967,Z4542,Z967,Z967⟩,⟨Z1827,Z5527,Z1827,Z1827⟩,⟨(R u56 Z2645 56),Z6386,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3564,(R (R Z7240 u28 28) u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3860,(R (R Z7519 u28 28) u92 92),(R u72 Z173 72)⟩,⟨Z1167,Z5096,Z1167,Z1167⟩,⟨(R (R Z2077 u103 103) u120 120),Z5697,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u49 Z2901 49),Z6582,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4265,(R Z7662 u88 88),(R u65 Z441 65)⟩,⟨Z1404,Z5322,Z1404,Z1404⟩,⟨(R u45 Z2298 45),Z5974,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6821 u88 88),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4430,(R Z7750 u98 98),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1590 93),Z5440,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),Z6146,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3351,(R Z7021 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z990,Z4572,Z990,Z990⟩,⟨Z1850,Z5553,Z1850,Z1850⟩,⟨(R Z2680 u120 120),(R Z6446 u64 64),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3618,(R (R Z7321 u28 28) u92 92),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R (R (R Z7332 u28 28) u88 88) u92 92),(R u1 Z18 1)⟩,⟨Z999,(R Z4583 u126 126),Z999,Z999⟩,⟨Z1861,Z5572,Z1861,Z1861⟩,⟨(R u113 Z2713 113),(R (R Z6454 u88 88) u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3873,(R Z7525 u98 98),(R Z191 u76 76)⟩,⟨Z1187,Z5102,Z1187,Z1187⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5707 u126 126),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2942,Z6594,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z460 12),Z4280,(R Z7671 u88 88),(R u12 Z460 12)⟩,⟨(R Z1410 u92 92),Z5329,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2315 109),(R (R Z5986 u28 28) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3080,(R (R Z6830 u28 28) u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4446,Z7769,(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5448,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2518 113),Z6162,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3372,Z7060,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3688,(R (R Z7349 u28 28) u92 92),Z35⟩,⟨(R (R Z1041 u88 88) u92 92),Z4620,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1924,Z5599,Z1924,Z1924⟩,⟨Z2751,(R (R Z6492 u64 64) u88 88),Z2751,Z2751⟩⟩,⟨⟨(R Z270 u8 8),Z4126,(R (R Z7579 u28 28) u92 92),(R Z270 u8 8)⟩,⟨(R u56 Z1216 56),(R Z5125 u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u106 (R Z2188 u98 98) 106),Z5744,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨(R u106 Z2992 106),Z6638,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4332,(R (R (R (R Z7696 u28 28) u64 64) u92 92) u98 98),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1488 93),Z5353,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2333 45),Z6020,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6851,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z920,Z4472,Z7801,Z920⟩,⟨(R Z1733 u42 42),Z5475,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2553 113),(R (R Z6250 u28 28) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3464,(R Z7128 u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3758,Z7378,(R Z87 u98 98)⟩,⟨Z1102,Z4707,Z1102,Z1102⟩,⟨(R Z1975 u98 98),Z5638,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z6526 u28 28) u92 92),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z298,Z4152,Z7612,Z298⟩,⟨(R Z1328 u28 28),Z5147,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2225,(R Z5788 u126 126),Z2225,Z2225⟩,⟨Z3028,(R Z6688 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4370,(R (R (R Z7717 u28 28) u64 64) u92 92),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1504 29),Z5381,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6062 u98 98),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3259,Z6923,Z3259,Z3259⟩⟩,⟨⟨Z942,Z4516,Z7849,Z942⟩,⟨Z1815,Z5510,Z1815,Z1815⟩,⟨(R u113 Z2604 113),(R Z6356 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3527,(R (R Z7177 u28 28) u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R Z7506 u88 88),(R u65 Z125 65)⟩,⟨(R Z1145 u88 88),Z5082,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5666,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u56 Z2850 56),(R Z6558 u98 98),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4183 u126 126),(R (R Z7645 u88 88) u98 98),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1376,Z5186,Z1376,Z1376⟩,⟨(R u12 Z2262 12),(R Z5862 u126 126),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3047,(R (R Z6795 u28 28) u92 92),Z3047,Z3047⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4410,(R Z7735 u98 98),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5420,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2482,Z6118,Z2482,Z2482⟩,⟨Z3320,(R Z6994 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z972,(R Z4548 u126 126),Z972,Z972⟩,⟨Z1832,Z5533,Z1832,Z1832⟩,⟨Z2663,(R Z6410 u98 98),Z2663,Z2663⟩,⟨Z3578,(R (R (R Z7247 u28 28) u64 64) u92 92),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7337 u88 88),(R u65 Z22 65)⟩,⟨Z1008,Z4599,Z1008,Z1008⟩,⟨(R Z1865 u98 98),Z5578,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2731,(R Z6462 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),Z3877,Z7546,(R u65 Z221 65)⟩,⟨(R Z1197 u88 88),Z5106,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),Z5714,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2953,Z6604,Z2953,Z2953⟩⟩,⟨⟨(R u12 Z471 12),Z4296,(R (R Z7677 u64 64) u88 88),(R u12 Z471 12)⟩,⟨(R u29 Z1469 29),Z5335,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z5994,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3089,(R (R Z6834 u28 28) u92 92),Z3089,Z3089⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4451,Z7774,(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5454,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2524 49),(R Z6186 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3433,(R (R Z7084 u28 28) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,(R Z7353 u98 98),(R u1 Z39 1)⟩,⟨(R u29 Z1051 29),(R Z4686 u126 126),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1940,(R Z5606 u126 126),Z1940,Z1940⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z6500 u28 28) u92 92),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z281,Z4134,(R (R Z7586 u28 28) u92 92),Z281⟩,⟨(R u29 Z1255 29),Z5129,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2198,Z5751,Z2198,Z2198⟩,⟨Z3004,(R Z6652 u64 64),Z3004,Z3004⟩⟩,⟨⟨(R u12 Z521 12),Z4347,(R (R Z7700 u28 28) u92 92),(R u12 Z521 12)⟩,⟨(R u93 Z1492 93),Z5363,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6028 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3182 u64 64),Z6859,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z924,Z4493,(R Z7807 u64 64),Z924⟩,⟨(R Z1737 u42 42),Z5480,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2576 49),Z6258,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,(R (R Z7136 u64 64) u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,Z7383,(R u1 Z91 1)⟩,⟨Z1111,(R Z4724 u126 126),Z1111,Z1111⟩,⟨(R u39 Z1987 39),Z5644,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2831,(R Z6534 u98 98),Z2831,Z2831⟩⟩,⟨⟨(R u15 Z317 15),Z4166,(R (R (R (R Z7633 u28 28) u88 88) u92 92) u98 98),(R u15 Z317 15)⟩,⟨Z1343,Z5156,Z1343,Z1343⟩,⟨Z2238,Z5806,Z2238,Z2238⟩,⟨Z3032,(R Z6700 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R u12 Z580 12),Z4380,(R (R Z7721 u28 28) u92 92),(R u12 Z580 12)⟩,⟨(R u29 Z1508 29),(R Z5388 u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2468 80),Z6078,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3296,Z6952,Z3296,Z3296⟩⟩,⟨⟨Z953,Z4530,Z953,Z953⟩,⟨Z1820,Z5518,Z1820,Z1820⟩,⟨(R u113 Z2614 113),Z6366,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3538,(R (R (R Z7227 u28 28) u88 88) u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R (R Z7511 u64 64) u88 88),(R u65 Z129 65)⟩,⟨Z1149,Z5087,Z1149,Z1149⟩,⟨(R u56 Z2042 56),Z5674,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2859 56),(R (R Z6568 u64 64) u98 98),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4188,(R Z7653 u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1383 u28 28),Z5313,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2273,(R Z5872 u126 126),Z2273,Z2273⟩,⟨Z3051,(R Z6808 u98 98),Z3051,Z3051⟩⟩,⟨⟨(R u80 Z710 80),(R Z4416 u126 126),(R Z7742 u98 98),(R u80 Z710 80)⟩,⟨(R u29 Z1566 29),Z5430,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),(R (R Z6126 u28 28) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3328,Z7004,Z3328,Z3328⟩⟩,⟨⟨Z982,Z4555,Z982,Z982⟩,⟨Z1836,(R Z5540 u126 126),Z1836,Z1836⟩,⟨Z2670,Z6422,Z2670,Z2670⟩,⟨Z3595,(R Z7282 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R Z7341 u88 88),(R u65 Z26 65)⟩,⟨Z1019,Z4604,Z1019,Z1019⟩,⟨Z1869,Z5585,Z1869,Z1869⟩,⟨Z2742,(R Z6470 u88 88),Z2742,Z2742⟩⟩,⟨⟨Z247,Z3881,(R Z7560 u64 64),Z247⟩,⟨Z1202,(R Z5113 u126 126),Z1202,Z1202⟩,⟨(R u106 Z2174 106),Z5720,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z2970 u42 42),Z6612,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u106 Z492 106),Z4310,(R (R Z7684 u64 64) u88 88),(R u106 Z492 106)⟩,⟨(R u29 Z1474 29),Z5341,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),Z6002,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3100 u92 92),(R Z6840 u98 98),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4462 u126 126),Z7778,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1659,Z5461,Z1659,Z1659⟩,⟨(R u49 Z2528 49),Z6198,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3452,(R Z7106 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,Z7363,(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),Z4692,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1953,Z5614,Z1953,Z1953⟩,⟨(R Z2785 u126 126),(R (R Z6508 u28 28) u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u72 Z286 72),Z4142,(R Z7590 u98 98),(R u72 Z286 72)⟩,⟨(R u93 Z1292 93),(R Z5136 u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,Z5776,Z2209,Z2209⟩,⟨Z3009,Z6660,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z530 15),Z4351,(R (R Z7706 u28 28) u92 92),(R u15 Z530 15)⟩,⟨(R u93 Z1496 93),Z5370,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6046,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6868 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z929,Z4502,Z7819,Z929⟩,⟨(R u39 Z1783 39),Z5498,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2586 49),Z6280,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3498,Z7148,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3771,(R Z7394 u64 64),(R u1 Z101 1)⟩,⟨Z1120,(R Z4732 u126 126),Z1120,Z1120⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z5652 u126 126),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6542 u98 98),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z332 72),Z4170,(R (R (R Z7637 u28 28) u88 88) u92 92),(R u72 Z332 72)⟩,⟨(R Z1354 u92 92),(R Z5163 u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2242,(R Z5814 u126 126),Z2242,Z2242⟩,⟨Z3037,Z6723,Z3037,Z3037⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4384,(R (R Z7725 u28 28) u92 92),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1528 93),(R Z5406 u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2473,Z6086,Z2473,Z2473⟩,⟨(R (R Z3311 u120 120) u126 126),(R Z6974 u88 88),(R (R Z3311 u120 120) u126 126),(R (R Z3311 u120 120) u126 126)⟩⟩,⟨⟨Z959,Z4534,Z959,Z959⟩,⟨Z1824,Z5522,Z1824,Z1824⟩,⟨Z2626,Z6380,Z2626,Z2626⟩,⟨Z3546,(R (R Z7237 u64 64) u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3856,(R (R Z7515 u28 28) u92 92),(R u12 Z149 12)⟩,⟨Z1155,Z5091,Z1155,Z1155⟩,⟨(R u72 Z2069 72),Z5679,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R u56 Z2865 56) u64 64),Z6576,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u1 Z421 1),Z4258,(R (R Z7659 u64 64) u88 88),(R u1 Z421 1)⟩,⟨Z1401,Z5317,Z1401,Z1401⟩,⟨(R u106 Z2282 106),Z5960,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3060,(R (R (R Z6818 u28 28) u88 88) u92 92),Z3060,Z3060⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4422,(R (R Z7747 u64 64) u98 98),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1580 93),Z5434,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z6138,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3337,Z7011,Z3337,Z3337⟩⟩,⟨⟨Z986,Z4569,Z986,Z986⟩,⟨Z1843,Z5548,Z1843,Z1843⟩,⟨(R Z2677 u120 120),Z6434,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3615,Z7315,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3677,(R (R Z7345 u28 28) u92 92),(R u65 Z30 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4615 u126 126),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u109 Z1905 109),Z5592,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2747 56),(R Z6478 u88 88),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z264,Z3886,(R Z7570 u88 88),Z264⟩,⟨(R u56 Z1208 56),Z5118,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u106 (R Z2184 u98 98) 106),Z5738,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨(R u106 Z2982 106),(R Z6626 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u106 Z504 106),Z4320,(R (R (R Z7690 u28 28) u92 92) u98 98),(R u106 Z504 106)⟩,⟨(R u93 Z1484 93),Z5347,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),Z6010,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6847 u64 64) u98 98),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z905,Z4467,(R Z7790 u64 64),Z905⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5467,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z6220,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3458,(R (R Z7119 u28 28) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,Z7373,(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),(R Z4702 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1971 u98 98),Z5620,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z6516 u28 28) u92 92),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z290,Z4147,Z7605,Z290⟩,⟨Z1307,Z5142,Z1307,Z1307⟩,⟨(R Z2214 u47 47),(R Z5781 u126 126),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3021,(R Z6672 u64 64),Z3021,Z3021⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4363 u126 126),(R (R Z7712 u28 28) u92 92),(R (R Z559 u76 76) u79 79)⟩,⟨Z1500,Z5376,Z1500,Z1500⟩,⟨(R u109 Z2420 109),(R Z6054 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3243,(R Z6880 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z933,Z4510,Z7833,Z933⟩,⟨Z1811,(R Z5506 u126 126),Z1811,Z1811⟩,⟨(R u49 Z2590 49),(R Z6291 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3506,(R Z7157 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,Z7498,(R u65 Z115 65)⟩,⟨Z1140,Z5076,Z1140,Z1140⟩,⟨(R (R u39 Z2003 39) u47 47),Z5658,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u56 Z2843 56),(R Z6550 u98 98),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u72 Z383 72),Z4179,(R (R (R Z7641 u28 28) u88 88) u92 92),(R u72 Z383 72)⟩,⟨Z1358,(R Z5181 u126 126),Z1358,Z1358⟩,⟨(R u12 Z2251 12),(R Z5855 u126 126),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3043,Z6751,Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4400,(R (R (R Z7731 u28 28) u64 64) u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),(R Z5415 u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2478,(R Z6100 u64 64),Z2478,Z2478⟩,⟨(R (R Z3316 u120 120) u126 126),(R (R Z6986 u28 28) u92 92),(R (R Z3316 u120 120) u126 126),(R (R Z3316 u120 120) u126 126)⟩⟩,⟨⟨Z968,Z4543,Z968,Z968⟩,⟨Z1828,Z5529,Z1828,Z1828⟩,⟨(R u56 Z2646 56),(R Z6402 u88 88),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3566,(R (R Z7241 u28 28) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3861,(R (R Z7520 u28 28) u92 92),(R u72 Z174 72)⟩,⟨Z1170,Z5097,Z1170,Z1170⟩,⟨Z2083,Z5699,Z2083,Z2083⟩,⟨(R u49 Z2907 49),Z6584,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4266,(R Z7663 u88 88),(R u65 Z446 65)⟩,⟨Z1406,(R Z5325 u126 126),Z1406,Z1406⟩,⟨(R u45 Z2299 45),Z5978,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6823 u88 88),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4432,(R (R Z7753 u64 64) u98 98),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1592 93),(R Z5441 u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2514 113),Z6148,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3352,(R Z7030 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z992,Z4577,Z992,Z992⟩,⟨Z1851,Z5554,Z1851,Z1851⟩,⟨Z2681,(R Z6448 u64 64),Z2681,Z2681⟩,⟨Z3619,Z7324,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7334 u88 88),(R u65 Z19 65)⟩,⟨Z1001,(R Z4584 u126 126),Z1001,Z1001⟩,⟨Z1862,Z5574,Z1862,Z1862⟩,⟨(R u113 Z2714 113),(R (R Z6456 u88 88) u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3874,Z7532,(R u1 Z195 1)⟩,⟨Z1193,Z5103,Z1193,Z1193⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5708,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2946,(R Z6598 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z462 12),Z4293,(R (R Z7672 u64 64) u88 88),(R u12 Z462 12)⟩,⟨(R Z1411 u92 92),Z5330,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z5988 u28 28) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3083,(R (R Z6831 u28 28) u92 92),Z3083,Z3083⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4447,Z7770,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5449,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6166 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3373,Z7064,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3703,(R (R Z7350 u28 28) u92 92),(R u1 Z36 1)⟩,⟨Z1042,Z4675,Z1042,Z1042⟩,⟨Z1934,Z5602,Z1934,Z1934⟩,⟨Z2754,(R (R (R Z6494 u28 28) u92 92) u98 98),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z275 72),Z4128,(R (R Z7580 u28 28) u92 92),(R u72 Z275 72)⟩,⟨(R u56 Z1219 56),Z5126,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2189,(R Z5745 u126 126),Z2189,Z2189⟩,⟨(R Z2994 u126 126),Z6640,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4334,(R (R Z7697 u28 28) u92 92),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1489 93),Z5354,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),Z6022,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3179 u64 64),(R Z6855 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z921,Z4474,(R Z7802 u64 64),Z921⟩,⟨(R Z1734 u42 42),Z5476,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2555 113),(R (R Z6251 u28 28) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3465,(R Z7129 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3759,Z7379,Z88⟩,⟨Z1106,Z4708,Z1106,Z1106⟩,⟨(R Z1976 u98 98),Z5640,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u39 Z2801 39),(R (R Z6528 u28 28) u92 92),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z300,Z4154,(R Z7626 u64 64),Z300⟩,⟨(R Z1329 u28 28),Z5151,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2235,Z5802,Z2235,Z2235⟩,⟨Z3029,Z6692,Z3029,Z3029⟩⟩,⟨⟨(R u12 Z567 12),Z4372,(R (R Z7718 u28 28) u92 92),(R u12 Z567 12)⟩,⟨(R u29 Z1505 29),Z5384,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6066,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3260,(R Z6947 u88 88),Z3260,Z3260⟩⟩,⟨⟨Z943,Z4518,Z943,Z943⟩,⟨(R Z1817 u103 103),Z5512,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z6358 u28 28) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3528,Z7181,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R Z7507 u88 88),(R u65 Z126 65)⟩,⟨Z1146,Z5083,Z1146,Z1146⟩,⟨(R u39 Z2035 39),Z5667,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u56 Z2852 56),(R Z6560 u98 98),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4184 u126 126),(R (R Z7646 u88 88) u98 98),(R u72 Z392 72)⟩,⟨Z1378,(R Z5190 u126 126),Z1378,Z1378⟩,⟨(R u106 Z2269 106),(R Z5866 u126 126),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3048,Z6803,Z3048,Z3048⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4413 u126 126),(R Z7736 u98 98),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1557 29),Z5422,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),Z6120,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3323,(R (R Z7000 u64 64) u98 98),Z3323,Z3323⟩⟩,⟨⟨Z979,Z4550,Z979,Z979⟩,⟨Z1833,Z5536,Z1833,Z1833⟩,⟨Z2664,(R Z6412 u98 98),Z2664,Z2664⟩,⟨Z3589,(R Z7249 u98 98),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7338 u88 88),(R u65 Z23 65)⟩,⟨(R Z1013 u28 28),Z4600,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R Z1866 u98 98),(R Z5579 u126 126),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2734,(R Z6464 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),Z3878,Z7547,(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),Z5109,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5715 u126 126),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2959,Z6606,Z2959,Z2959⟩⟩,⟨⟨(R u12 Z473 12),Z4302,(R Z7678 u88 88),(R u12 Z473 12)⟩,⟨(R u29 Z1470 29),(R Z5338 u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z5996,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3090,(R (R Z6835 u28 28) u92 92),Z3090,Z3090⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4452,(R Z7775 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1642 80),Z5455,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2525 49),(R (R Z6190 u28 28) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3434,Z7089,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R Z7354 u98 98),(R u1 Z40 1)⟩,⟨(R u29 Z1056 29),(R Z4687 u126 126),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1943,Z5607,Z1943,Z1943⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6502 u28 28) u92 92),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z283,Z4136,(R (R (R Z7587 u28 28) u64 64) u92 92),Z283⟩,⟨(R u93 Z1281 93),Z5132,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2199,(R Z5752 u126 126),Z2199,Z2199⟩,⟨Z3005,Z6654,Z3005,Z3005⟩⟩,⟨⟨(R u12 Z522 12),Z4348,(R (R Z7703 u28 28) u92 92),(R u12 Z522 12)⟩,⟨(R u93 Z1493 93),Z5364,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z6030,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3183,(R Z6862 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z925,Z4494,Z7808,Z925⟩,⟨Z1765,Z5494,Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6262,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3491,Z7137,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,Z7384,(R u1 Z92 1)⟩,⟨Z1114,Z4726,Z1114,Z1114⟩,⟨(R u39 Z1990 39),(R Z5645 u126 126),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6536 u98 98),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4167,(R (R (R Z7634 u28 28) u88 88) u92 92),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1350,Z5159,Z1350,Z1350⟩,⟨Z2239,Z5808,Z2239,Z2239⟩,⟨Z3033,(R Z6712 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4381,(R (R (R Z7722 u28 28) u64 64) u92 92),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1509 29),Z5389,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2470 80),Z6080,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3297,(R Z6958 u64 64),Z3297,Z3297⟩⟩,⟨⟨Z954,Z4531,Z954,Z954⟩,⟨Z1821,(R Z5519 u126 126),Z1821,Z1821⟩,⟨(R u113 Z2615 113),Z6368,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3540,(R Z7229 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R (R (R Z7512 u28 28) u92 92) u98 98),(R u65 Z130 65)⟩,⟨Z1151,Z5088,Z1151,Z1151⟩,⟨(R u56 Z2044 56),Z5675,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6570,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z406,Z4254,(R Z7654 u88 88),Z406⟩,⟨(R Z1384 u28 28),Z5314,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2274,Z5954,Z2274,Z2274⟩,⟨Z3052,Z6810,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z712 80),Z4418,(R Z7743 u98 98),(R u80 Z712 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5431,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2507 113),(R (R Z6128 u28 28) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3331,(R Z7008 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z983,Z4556,Z983,Z983⟩,⟨Z1837,Z5541,Z1837,Z1837⟩,⟨Z2674,Z6426,Z2674,Z2674⟩,⟨Z3596,Z7307,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R (R Z7342 u64 64) u88 88),(R u65 Z27 65)⟩,⟨Z1025,Z4611,Z1025,Z1025⟩,⟨(R Z1870 u98 98),(R Z5586 u126 126),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2743,(R Z6472 u88 88),Z2743,Z2743⟩⟩,⟨⟨Z255,Z3882,(R Z7563 u64 64),Z255⟩,⟨Z1203,Z5114,Z1203,Z1203⟩,⟨(R u106 Z2175 106),Z5722,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z2971 u42 42),Z6614,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u106 Z495 106),Z4314,(R Z7685 u88 88),(R u106 Z495 106)⟩,⟨(R u29 Z1476 29),Z5342,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2324 109),Z6004,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3101 u92 92),(R Z6841 u98 98),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z883,(R Z4463 u126 126),(R Z7781 u64 64),Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5462 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z6202,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3454,(R Z7110 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R Z7369 u64 64),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),Z4698,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1954,(R Z5615 u126 126),Z1954,Z1954⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z6510 u28 28) u92 92),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z287 72),Z4143,(R Z7591 u98 98),(R u72 Z287 72)⟩,⟨(R u93 Z1293 93),Z5137,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2210 u47 47),(R Z5777 u126 126),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3011,Z6666,Z3011,Z3011⟩⟩,⟨⟨(R u15 Z531 15),Z4352,(R (R Z7707 u28 28) u92 92),(R u15 Z531 15)⟩,⟨(R u93 Z1497 93),(R Z5371 u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),Z6048,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6869,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z930,(R Z4506 u126 126),(R Z7822 u64 64),Z930⟩,⟨Z1789,Z5500,Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z6286,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3500,(R Z7151 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R Z7489 u88 88),(R u1 Z102 1)⟩,⟨Z1121,Z5073,Z1121,Z1121⟩,⟨(R (R u39 Z1999 39) u47 47),Z5653,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6544 u98 98),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4171,(R (R (R Z7638 u28 28) u88 88) u92 92),(R (R Z352 u79 79) u103 103)⟩,⟨(R Z1355 u92 92),Z5164,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2247,Z5815,Z2247,Z2247⟩,⟨Z3038,(R Z6738 u98 98),Z3038,Z3038⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4386,(R (R (R Z7726 u28 28) u64 64) u92 92),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1529 93),Z5409,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2474 80),Z6088,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R (R Z3312 u120 120) u126 126),(R Z6975 u88 88),(R (R Z3312 u120 120) u126 126),(R (R Z3312 u120 120) u126 126)⟩⟩,⟨⟨Z960,Z4535,Z960,Z960⟩,⟨Z1825,Z5523,Z1825,Z1825⟩,⟨Z2628,Z6382,Z2628,Z2628⟩,⟨Z3547,(R (R (R Z7238 u28 28) u92 92) u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3858,(R (R Z7516 u28 28) u92 92),(R u12 Z161 12)⟩,⟨Z1158,Z5092,Z1158,Z1158⟩,⟨(R u72 Z2071 72),Z5693,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R u56 Z2866 56) u64 64),Z6578,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4260,(R Z7660 u88 88),(R u65 Z434 65)⟩,⟨Z1402,Z5318,Z1402,Z1402⟩,⟨Z2285,Z5966,Z2285,Z2285⟩,⟨Z3066,(R (R Z6819 u88 88) u98 98),Z3066,Z3066⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4426,(R Z7748 u98 98),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1581 93),Z5437,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z6140,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3339,(R Z7015 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z988,Z4570,Z988,Z988⟩,⟨Z1844,(R Z5549 u126 126),Z1844,Z1844⟩,⟨Z2678,Z6436,Z2678,Z2678⟩,⟨Z3616,(R Z7319 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3680,(R (R Z7346 u28 28) u92 92),(R u65 Z31 65)⟩,⟨(R Z1038 u88 88),(R Z4616 u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1906 109),Z5593,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2748 56),(R Z6480 u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z265,Z3934,(R Z7571 u88 88),Z265⟩,⟨(R u56 Z1210 56),Z5121,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u106 Z2185 106),Z5740,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u106 Z2986 106),(R Z6628 u64 64),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u106 Z505 106),Z4322,(R (R (R Z7691 u28 28) u92 92) u98 98),(R u106 Z505 106)⟩,⟨(R u93 Z1485 93),Z5349,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,Z6012,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6848,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z906,Z4468,(R Z7793 u64 64),Z906⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5468,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),Z6238,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3460,(R (R Z7120 u28 28) u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,Z7375,(R u65 Z66 65)⟩,⟨Z1095,(R Z4703 u126 126),Z1095,Z1095⟩,⟨(R Z1972 u98 98),Z5622,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u56 Z2794 56),(R (R Z6518 u28 28) u92 92),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z291,Z4148,Z7606,Z291⟩,⟨Z1316,Z5143,Z1316,Z1316⟩,⟨(R Z2215 u47 47),Z5782,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3023,Z6674,Z3023,Z3023⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4364 u126 126),(R (R Z7713 u28 28) u92 92),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1501 29),Z5377,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6056 u88 88),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3245,(R Z6905 u88 88),Z3245,Z3245⟩⟩,⟨⟨Z934,Z4511,(R Z7836 u64 64),Z934⟩,⟨(R Z1812 u103 103),Z5507,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2591 49),(R Z6292 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3512,(R Z7162 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R (R (R Z7501 u28 28) u88 88) u92 92),(R u65 Z116 65)⟩,⟨(R Z1142 u88 88),Z5077,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2030,Z5660,Z2030,Z2030⟩,⟨(R u56 Z2844 56),(R Z6552 u98 98),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4180,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u92 92),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1359 u92 92),Z5182,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u12 Z2252 12),Z5856,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3044,(R (R Z6753 u28 28) u92 92),Z3044,Z3044⟩⟩,⟨⟨Z671,Z4402,(R (R (R Z7732 u28 28) u64 64) u92 92),Z671⟩,⟨Z1553,(R Z5417 u126 126),Z1553,Z1553⟩,⟨(R u80 Z2479 80),Z6102,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3317,(R (R Z6987 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z969,(R Z4545 u126 126),Z969,Z969⟩,⟨Z1829,(R Z5530 u126 126),Z1829,Z1829⟩,⟨(R u56 Z2647 56),(R Z6404 u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3572,(R (R Z7243 u28 28) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3864,(R (R (R Z7521 u28 28) u64 64) u92 92),(R u72 Z179 72)⟩,⟨Z1171,Z5099,Z1171,Z1171⟩,⟨(R u45 Z2095 45),(R Z5700 u126 126),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2921 113),Z6586,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4270,(R (R Z7666 u64 64) u88 88),(R u65 Z447 65)⟩,⟨(R Z1407 u92 92),Z5326,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z5980,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6826 u88 88),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4434,(R Z7755 u98 98),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1594 93),Z5442,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),Z6150,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3353,(R (R Z7042 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z993,Z4579,Z993,Z993⟩,⟨Z1852,Z5556,Z1852,Z1852⟩,⟨(R u49 Z2682 49),(R (R (R Z6450 u28 28) u88 88) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3620,Z7327,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40518 ok40518)
