import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s32640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 8560172046994641551398) (lf 57349)) (node (lf 10625612834976808763408) (lf 112160789856286) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 11806208975238779568160) (lf 1130511268005314572) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443580645) (lf 7969741112153366380552) (lf 16443580645) (lf 16443580645))) (node (node (lf 79791760533807327459983364) (lf 10940039198) (lf 1153056757691367492) (lf 79791760533807327459983364)) (node (lf 59926403915789) (lf 16107044942) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167947789) (lf 1071941933532561430) (lf 5167947789) (lf 5167947789)) (node (lf 139104396091565) (lf 9002983962463372509196) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2214731791) (lf 1080976073842098252) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593337364) (lf 1080958476085690412) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 882806692436803640) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461525) (lf 1153029266679037972) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6715326495144419672198) (lf 8855446040869469945872) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 466969) (lf 954868679756595264) (lf 466969) (lf 466969)) (node (lf 9224371956932425629850) (lf 1130538762238869612) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162371) (lf 1044943972181000224) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3162467) (lf 9076861025044543668262) (lf 1335443)) (node (lf 1026915284114751620) (lf 138550008840236) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 747682759824424974) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1153029265873731592) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 1597512) (lf 1153049062452035672) (lf 1155085)) (node (lf 7449468943) (lf 7084333437505344225310) (lf 7449468943) (lf 7449468943)) (node (lf 7449731143) (lf 129752774836256) (lf 7449731143) (lf 7449731143)) (node (lf 7449960527) (lf 7969732108252646506510) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731948680) (lf 86871082516496) (lf 9731948680) (lf 9731948680)) (node (lf 9002857885867424645268) (lf 8855301942174068244526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577667271) (lf 972885282054144068) (lf 16577667271) (lf 16577667271)) (node (lf 7986913369) (lf 9076536757075279380502) (lf 7986913369) (lf 7986913369))) (node (node (lf 48929945329673) (lf 6346391613663047041048) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564861) (lf 8855446073854818779212) (lf 1564861) (lf 1564861)) (node (lf 6510338127) (lf 639585916024897544) (lf 6510338127) (lf 6510338127)) (node (lf 3195149) (lf 1108019656671526944) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 9002983986652628320312) (lf 10000375941)) (node (lf 2617548809) (lf 116560312827956) (lf 2617548809) (lf 2617548809)) (node (lf 12027628456416746422278) (lf 140754333843470) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 860233) (lf 1153051256106614792) (lf 860233) (lf 860233))) (node (node (lf 7527046280383705464964) (lf 16912449603) (lf 9076897092324469669996) (lf 7527046280383705464964)) (node (lf 3154485265) (lf 9297978755151535980574) (lf 3154485265) (lf 3154485265)) (node (lf 7583932489) (lf 1130512369127571492) (lf 7583932489) (lf 7583932489)) (node (lf 7584211049) (lf 8560172033800502018062) (lf 7584211049) (lf 7584211049))) (node (node (lf 99516071190661) (lf 7084261372214724771856) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505339063) (lf 7084369478396991160372) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385289) (lf 1130531063107223622) (lf 5973385289) (lf 5973385289)) (node (lf 2056427) (lf 1153056754604359702) (lf 2056427) (lf 2056427))) (node (node (lf 119309428007049) (lf 7527055291976643887128) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548349) (lf 828747552714588168) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942040) (lf 6051207670890045292552) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326247) (lf 9076626836764408348708) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 1153030369411907652) (lf 9597689991)) (node (lf 860169) (lf 123158187999296) (lf 860169) (lf 860169)) (node (lf 5973286981) (lf 1130537656821645332) (lf 5973286981) (lf 5973286981)) (node (lf 68727060930637) (lf 6789140486433576091660) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96217938927759) (lf 918841538044854318) (lf 96217938927759) (lf 96217938927759)) (node (lf 11216124835161132335120) (lf 7084333445201925619756) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 14295916691) (lf 1130511269750145062) (lf 14295916691) (lf 14295916691)) (node (lf 7986896979) (lf 1107966880112705556) (lf 7986896979) (lf 7986896979))) (node (node (lf 87421443301523) (lf 8855220860888101011472) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655861) (lf 9298239976024551850036) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 140751985139800) (lf 680011) (lf 680011)) (node (lf 9335178535360133824700) (lf 882806686598234144) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 105014031999119) (lf 83568118792216) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592287) (lf 140747891343368) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 1098953083653980168) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 8707908128071660404772) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3342675) (lf 7969885243834116915238) (lf 1106053)) (node (lf 417827) (lf 131951999451166) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 1062934733606715404) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 1153012773199069192) (lf 15906676933) (lf 15906676933))) (node (node (lf 684626317392527492) (lf 13087637548) (lf 8707908146763358076998) (lf 684626317392527492)) (node (lf 130304812884133) (lf 138552693194836) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 90170355646496) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 1153052355886694412) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2214731789) (lf 131954482479182) (lf 2214731789) (lf 2214731789)) (node (lf 134702322573477) (lf 1080958476085739564) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 1130522266074546232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980628) (lf 9003056024455457079316) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 31337759301653) (lf 94568200896536) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703129) (lf 9298113881832055013440) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389402717) (lf 1130538762373087342) (lf 8389402717) (lf 8389402717)) (node (lf 3227907) (lf 1044953867785797664) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3342691) (lf 7969876246530466807864) (lf 872488965)) (node (lf 3691372583) (lf 11677532206) (lf 3691372583) (lf 3691372583)) (node (lf 97926681079912863791333380) (lf 882790748645785614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 9002902895471056437256) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017446539126980612) (lf 1335374) (lf 9076897081329353392216) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 9297942726354516951070) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197523471) (lf 138005084799008) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192090799) (lf 1153011674090078222) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659219) (lf 100065222246416) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 918829986730311726) (lf 65424767508519) (lf 65424767508519)) (node (lf 14161600663) (lf 1062957274601717828) (lf 14161600663) (lf 14161600663)) (node (lf 7986683961) (lf 8560117995003019984918) (lf 7986683961) (lf 7986683961))) (node (node (lf 48932092911641) (lf 711652308840333336) (lf 48932092911641) (lf 48932092911641)) (node (lf 2056381) (lf 698134917183275016) (lf 2056381) (lf 2056381)) (node (lf 6375989279) (lf 8559928836122088685576) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 7969741127546529169444) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 9076843020541638803512) (lf 13221666949)) (node (lf 860199) (lf 105565330604086) (lf 860199) (lf 860199)) (node (lf 15503777927) (lf 1130493676355878932) (lf 15503777927) (lf 15503777927)) (node (lf 15638249700) (lf 639588115048153100) (lf 15638249700) (lf 15638249700))) (node (node (lf 1171471) (lf 864780749256523806) (lf 1153056760912593012) (lf 1171471)) (node (lf 925743) (lf 9298023791147809767454) (lf 925743) (lf 925743)) (node (lf 7584096329) (lf 1062939682415673380) (lf 7584096329) (lf 7584096329)) (node (lf 925805) (lf 8560262105793049591822) (lf 925805) (lf 925805))) (node (node (lf 810731505810817156) (lf 6420241635954756255760) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135801968418967) (lf 8265006135112823734324) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288921) (lf 1130534361642156102) (lf 6510288921) (lf 6510288921)) (node (lf 1711436585662906428) (lf 1044925280483049504) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 7969822186296669536392) (lf 9297942723055982067736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094074925) (lf 891797947497889800) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 7969669054559328321544) (lf 843877) (lf 843877)) (node (lf 3277107) (lf 8707745998485074772004) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10134610055) (lf 10939924496) (lf 9002983993249698086980) (lf 10134610055)) (node (lf 11745468587) (lf 639048) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 137998775877654) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792233005) (lf 7231952416195958210572) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 711647915559436422) (lf 864790095440904244) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12282405043) (lf 7084360466799689891884) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 1130522264866586662) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880243) (lf 1153011674492731412) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985504407) (lf 9297969740255699828752) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655833) (lf 1008906378532159542) (lf 3825655833) (lf 3825655833)) (node (lf 1810635) (lf 1071984265065775208) (lf 1810635) (lf 1810635)) (node (lf 210014103650366) (lf 1062950674377408544) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 999903581552459918) (lf 9298077831044803428376) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516151) (lf 698139315498287116) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 6789140484234552836104) (lf 1925283) (lf 1925283)) (node (lf 3522881) (lf 1153049058962374692) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 8560262118987189125158) (lf 1597573)) (node (lf 1466531) (lf 100067101294636) (lf 1466531) (lf 1466531)) (node (lf 140750441906360) (lf 1098963530625744908) (lf 140750441906360) (lf 140750441906360)) (node (lf 15369543845) (lf 8560117987306438590472) (lf 15369543845) (lf 15369543845))) (node (node (lf 83572548509828) (lf 12080930868) (lf 9076861042636729712710) (lf 83572548509828)) (node (lf 1062952877763674276) (lf 6420241643651337650206) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121509793800333) (lf 101165472088096) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855504637150434525356) (lf 882783596853854222) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2214731785) (lf 5829855753602429288464) (lf 2214731785) (lf 2214731785)) (node (lf 134702591025317) (lf 8264952088618760306734) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 1130533261190987832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041811574325428) (lf 1153055654958497812) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 48930482233367) (lf 105563317338136) (lf 48930482233367) (lf 48930482233367)) (node (lf 105565532897432) (lf 123151745400904) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101305045) (lf 140754334679156) (lf 15101305045) (lf 15101305045)) (node (lf 3449251) (lf 140751984590880) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3211631) (lf 9002893914660080746552) (lf 2483134469)) (node (lf 127005338427527) (lf 123156980039726) (lf 127005338427527) (lf 127005338427527)) (node (lf 125907840311429) (lf 1130522263255973902) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781959) (lf 9002983960264349253640) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787531) (lf 14227767363) (lf 9076861061328427384936) (lf 112709673787531)) (node (lf 855780147877691534) (lf 7822230222052832739358) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5302231057) (lf 17181925408) (lf 5302231057) (lf 5302231057)) (node (lf 1080995317913796782) (lf 8781397854696597929998) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161207443) (lf 9664315408) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 954858784151945262) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917878626533526) (lf 1130537660042870852) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 7047159865) (lf 1153029266813255702) (lf 7047159865) (lf 7047159865))) (node (node (lf 101715094462613) (lf 8264852997332330070040) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056383) (lf 698139315229851656) (lf 2056383) (lf 2056383)) (node (lf 1826975) (lf 5534689829625983565832) (lf 1826975) (lf 1826975)) (node (lf 3424537) (lf 9002758795676143108132) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 9003083065844430651448) (lf 2617319431)) (node (lf 466981) (lf 116560447045686) (lf 466981) (lf 466981)) (node (lf 57729259987013) (lf 882790749048438804) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 7305586270103599759372) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789794827) (lf 819749701120606252) (lf 43432789794827) (lf 43432789794827)) (node (lf 368657) (lf 8265060166213724373022) (lf 368657) (lf 368657)) (node (lf 12396716463577138528272) (lf 1130537657895387172) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 141303419363561) (lf 1153052356020912142) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 954862087049461892) (lf 8855211853688846254096) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925158) (lf 918833285265195060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272217) (lf 140750777180230) (lf 15101272217) (lf 15101272217)) (node (lf 141304224719069) (lf 1107975676205760544) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1302683) (lf 7084369463003828371480) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 1044920334828765192) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 738665108095631368) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 8560181053094384680996) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 878301992559493136) (lf 9003056050843736145988) (lf 13355901063)) (node (lf 15772016811) (lf 16912449608) (lf 15772016811) (lf 15772016811)) (node (lf 7047028745) (lf 828747553654112278) (lf 7047028745) (lf 7047028745)) (node (lf 132507057873069) (lf 8781478918390379118604) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 783713206178758790) (lf 105564055650368) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308953267) (lf 8855247897879028072492) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 1130533259983028262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566565) (lf 7305739396888977145876) (lf 8389566565) (lf 8389566565))) (node (node (lf 12282175639) (lf 7822284257551779889168) (lf 12282175639) (lf 12282175639)) (node (lf 35737953542169) (lf 9298077847537477845046) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 1130538761970434152) (lf 1827019) (lf 1827019)) (node (lf 141304224555201) (lf 891820483057057824) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 53328528793625) (lf 8855446045267516456984) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575607) (lf 137998104789004) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 8560027915313891016712) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 7231952430489609371686) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 8781695105466144456742) (lf 1597575)) (node (lf 99517413499013) (lf 11543363628) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 698140415144149006) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 8560172030501967134728) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 12886237248) (lf 8707908156658962727000) (lf 11476787339)) (node (lf 1062952877763625100) (lf 774706002561171486) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062962225558880396) (lf 108862053597216) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 1098956382188863502) (lf 1957999) (lf 1957999))) (node (node (lf 79724123619464) (lf 7526956208386795044880) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759972) (lf 8264961095818015064110) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564352151) (lf 1130538758749208632) (lf 14564352151) (lf 14564352151)) (node (lf 16577880247) (lf 1107967979624333334) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143619751945) (lf 116558433779736) (lf 18143619751945) (lf 18143619751945)) (node (lf 499755) (lf 1080987063388209224) (lf 499755) (lf 499755)) (node (lf 16980353237) (lf 6124949611188743929864) (lf 16980353237) (lf 16980353237)) (node (lf 3211529) (lf 140753058463776) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 8781541992974418231352) (lf 9463472261)) (node (lf 1035927981061849222) (lf 105565196386356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026937276495052932) (lf 1071941932995690510) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 9003056017858387312648) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 15033983072) (lf 1153055660595642472) (lf 112711552868493)) (node (lf 1071961176664227982) (lf 819741998834958366) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7584096335) (lf 1130504672546062372) (lf 7584096335) (lf 7584096335)) (node (lf 1974385) (lf 8781478919489890746382) (lf 1974385) (lf 1974385))) (node (node (lf 46732801155093) (lf 138548129792016) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 8265096203806836424750) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568218308758) (lf 140754334285892) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1693418338057388088) (lf 8781695096670051434518) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 119309428007063) (lf 7084324427007554584600) (lf 119309428007063) (lf 119309428007063)) (node (lf 1400987) (lf 738675560167014408) (lf 1400987) (lf 1400987)) (node (lf 141302345490649) (lf 7305577260705321746440) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440927) (lf 7969822192339821985828) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764852231) (lf 3539325) (lf 8560181070686570725444) (lf 4764852231)) (node (lf 7046897701) (lf 12885491776) (lf 7046897701) (lf 7046897701)) (node (lf 4899528713) (lf 1062934734143586324) (lf 4899528713) (lf 4899528713)) (node (lf 9224444023324234301610) (lf 1062926485121400844) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87420906365067) (lf 1135001675037114412) (lf 87420906365067) (lf 87420906365067)) (node (lf 532497) (lf 1134993975838097438) (lf 532497) (lf 532497)) (node (lf 1728595) (lf 140754334023716) (lf 1728595) (lf 1728595)) (node (lf 140753663541484) (lf 828743699054985236) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 17044108140551) (lf 783705504831881232) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076653868811560468630) (lf 1008905279020580916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 1062968269717995608) (lf 761939) (lf 761939)) (node (lf 9445872513900345131228) (lf 1044926379994693664) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 18144022421519) (lf 7822284261949826400280) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980091053) (lf 1071941932593037320) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 891787497707929608) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 1153030367264423972) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1677860873) (lf 10939990040) (lf 9076861041537218084932) (lf 1677860873)) (node (lf 3020201997) (lf 131955086458956) (lf 3020201997) (lf 3020201997)) (node (lf 13758980235) (lf 1130512368188047382) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091621) (lf 9002893890470824935436) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140973581) (lf 13086867528) (lf 1140973581) (lf 1140973581)) (node (lf 64325255864357) (lf 8265006130714777223212) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771155) (lf 1107976778201088038) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727329169461) (lf 9076626827968315326484) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985488007) (lf 9298077826646756917264) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825639449) (lf 9298167919530025418806) (lf 3825639449) (lf 3825639449)) (node (lf 2056403) (lf 1099008061853302892) (lf 2056403) (lf 2056403)) (node (lf 141304157438144) (lf 1071964470836232224) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 35736342700049) (lf 98966650126366) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819292319) (lf 1130494775330652172) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 1153011673687425032) (lf 7852564549) (lf 7852564549)) (node (lf 3227975) (lf 9076626837863919976486) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 8707745999584586399782) (lf 90117)) (node (lf 303139) (lf 10603839518) (lf 303139) (lf 303139)) (node (lf 141300197744825) (lf 891797947766325260) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241477) (lf 8560036922513145774088) (lf 15638241477) (lf 15638241477))) (node (node (lf 84122371432583) (lf 13087522846) (lf 8560262136579375169606) (lf 84122371432583)) (node (lf 95119232770189) (lf 16912449614) (lf 95119232770189) (lf 95119232770189)) (node (lf 7315496973) (lf 1130534358420930582) (lf 7315496973) (lf 7315496973)) (node (lf 132507057627309) (lf 9003056020057410568204) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 139279) (lf 1135019269370642508) (lf 139279) (lf 139279)) (node (lf 93091568025198314593222676) (lf 1135001672419442732) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771093) (lf 1130511270958104632) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461493) (lf 8560181044298291658772) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1253401) (lf 9298167898639304491024) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 1008911876090347584) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 140754334613612) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 1071965570347876384) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3195235) (lf 1153052357631524902) (lf 1597587)) (node (lf 1026919682161262724) (lf 98967723868206) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412161093) (lf 1130494775464869902) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 7969885227341442498568) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217707533) (lf 13691543628) (lf 8781713147352444665944) (lf 42334217707533)) (node (lf 61026049810471) (lf 783713201413275678) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302181903) (lf 138004547862560) (lf 5302181903) (lf 5302181903)) (node (lf 7449927759) (lf 8560027918612425900046) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731932296) (lf 94567664025616) (lf 9731932296) (lf 9731932296)) (node (lf 1499191) (lf 918829986596061230) (lf 1499191) (lf 1499191)) (node (lf 14564253847) (lf 1130522266879852612) (lf 14564253847) (lf 14564253847)) (node (lf 7986913337) (lf 1153011674626949142) (lf 7986913337) (lf 7986913337))) (node (node (lf 48932092846101) (lf 6420178589958019465240) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548467) (lf 1080987063388209230) (lf 1548467) (lf 1548467)) (node (lf 794719) (lf 6051171642093026263048) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 140753863868448) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 9076770962947600744504) (lf 11074117765)) (node (lf 7046750245) (lf 123157382692916) (lf 7046750245) (lf 7046750245)) (node (lf 98531217785703672605851654) (lf 698140415546802196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957033582820) (lf 1153052355618258952) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 918828891648401546) (lf 16913031292) (lf 1153055660864077932) (lf 918828891648401546)) (node (lf 7583686701) (lf 864777994706092062) (lf 7583686701) (lf 7583686701)) (node (lf 5167980561) (lf 1130522264732368932) (lf 5167980561) (lf 5167980561)) (node (lf 925807) (lf 1153029266276384782) (lf 925807) (lf 925807))) (node (node (lf 117108257235077) (lf 711647911196475408) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 7822239241346715402292) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972287513) (lf 1062958374113345606) (lf 48933972287513) (lf 48933972287513)) (node (lf 2072701) (lf 747687700647411744) (lf 2072701) (lf 2072701))) (node (node (lf 828746454143238280) (lf 783709903281045528) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575925) (lf 1130504670667014152) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668572) (lf 6789077433839769534472) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457327) (lf 7305793448880598712356) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134560903) (lf 3473791) (lf 8560262135479863541828) (lf 10134560903)) (node (lf 7046897673) (lf 131954281152576) (lf 7046897673) (lf 7046897673)) (node (lf 7047028805) (lf 140747891441684) (lf 7047028805) (lf 7047028805)) (node (lf 68727060930605) (lf 7305649320498383061004) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911371) (lf 95668451000366) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466419) (lf 7527055302971760164908) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 891803996086911014) (lf 1990867) (lf 1990867)) (node (lf 16577896691) (lf 140747420729364) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834835) (lf 9297942718657935556624) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543159) (lf 8265006136212335362102) (lf 4362543159) (lf 4362543159)) (node (lf 12765570287955020955674) (lf 140754334449752) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 210014640652382) (lf 891813885987192864) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 855771350710796430) (lf 954846689523990552) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 532543) (lf 140754333794312) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 1107960283042938888) (lf 1892515) (lf 1892515)) (node (lf 3375425) (lf 8781695104366632828964) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 8560181054193896308774) (lf 1138821)) (node (lf 1351843) (lf 138549069316126) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 1130533258238197772) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 7231952413996934955016) (lf 15906676901) (lf 15906676901))) (node (node (lf 79174032212100) (lf 11678277678) (lf 9003056051943247773766) (lf 79174032212100)) (node (lf 130303739076749) (lf 131956428636256) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 137999715434528) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 6051198666989325418510) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2214731789) (lf 138551552344142) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447589) (lf 1135001672419491884) (lf 103916265447589) (lf 103916265447589)) (node (lf 8117540287063797563540) (lf 1044936279022436408) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513980596) (lf 1153049057888632852) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 48929945346069) (lf 95667712540696) (lf 48929945346069) (lf 48929945346069)) (node (lf 105565532897460) (lf 112155421147208) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820749) (lf 140754334629998) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 1062968266563715104) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3195245) (lf 8560172056890246201400) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 112161863598126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 1130511268139532302) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 1153030365385375752) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887797121270329483274) (lf 639043) (lf 1153055659521900632) (lf 9887797121270329483274)) (node (lf 131403384971431) (lf 6715425577628246376478) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302231113) (lf 135250333057056) (lf 5302231113) (lf 5302231113)) (node (lf 132507192058031) (lf 7305658328797149446158) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 105562780467216) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508503) (lf 7822338317239982850094) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577618071) (lf 1130533261996294212) (lf 16577618071) (lf 16577618071)) (node (lf 7852597337) (lf 1153022669743390742) (lf 7852597337) (lf 7852597337))) (node (node (lf 48932092846089) (lf 7526983234382605828120) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564851) (lf 1130480481410842632) (lf 1564851) (lf 1564851)) (node (lf 778271) (lf 8707502788712033533960) (lf 778271) (lf 778271)) (node (lf 3260687) (lf 8560036937906308562980) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 1153049060304551992) (lf 13221798021)) (node (lf 3825524745) (lf 12214403126) (lf 3825524745) (lf 3825524745)) (node (lf 126457193447558) (lf 747682760227078164) (lf 126457193447558) (lf 126457193447558)) (node (lf 16108036326) (lf 7231790286609372577804) (lf 16108036326) (lf 16108036326))) (node (node (lf 25840603766799) (lf 89620801503262) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583834159) (lf 86866653675550) (lf 7583834159) (lf 7583834159)) (node (lf 6510157841) (lf 1130533259848810532) (lf 6510157841) (lf 6510157841)) (node (lf 925801) (lf 8781695092272004923406) (lf 925801) (lf 925801))) (node (node (lf 954846693886673028) (lf 7084324422609508073488) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802505322647) (lf 9298023803242437673012) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973286937) (lf 1098987171132375110) (lf 5973286937) (lf 5973286937)) (node (lf 1711436585126035516) (lf 1062939679260966944) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 972878684850667656) (lf 6715425574329711493144) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389107765) (lf 1130512367248523272) (lf 8389107765) (lf 8389107765)) (node (lf 876645) (lf 8559964864919107715080) (lf 876645) (lf 876645)) (node (lf 3375413) (lf 9002893903664964468772) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 13087408144) (lf 9076770969544670511172) (lf 11208351879)) (node (lf 11611234443) (lf 14227767368) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 738675561106538518) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016382146554406048989228) (lf 7969822179145682452492) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 783705509597364358) (lf 98966985883700) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170899) (lf 7527082324569524437036) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 1044926383417786406) (lf 48933972254741) (lf 48933972254741)) (node (lf 16309182643) (lf 6789149498030877360148) (lf 16309182643) (lf 16309182643))) (node (node (lf 10671562903) (lf 819734302253563920) (lf 10671562903) (lf 10671562903)) (node (lf 466999) (lf 1080963973643829302) (lf 466999) (lf 466999)) (node (lf 2056413) (lf 1130534363923857512) (lf 2056413) (lf 2056413)) (node (lf 1720439936224313406) (lf 1098979471933243424) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 8191210140077751713934) (lf 954846689524039704) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 1130484879725854732) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 7231862342004387381256) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 9076861023945032040484) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 8781623047872106397734) (lf 1138823)) (node (lf 1351717) (lf 105564659515436) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 1130537656284774412) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 1153022668803866632) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1006739467) (lf 13087703092) (lf 1153051260267364422) (lf 1006739467)) (node (lf 1062944631225090188) (lf 6715389548831227346974) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 138001057775648) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368015970476) (lf 891790796242812942) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 139273) (lf 6346364587667236257808) (lf 139273) (lf 139273)) (node (lf 134702591025301) (lf 7084369475098456277038) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834291348) (lf 1071957876786708536) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023543) (lf 1153056754470141972) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 10201137176) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565532881048) (lf 131948912164936) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101305037) (lf 140754334695542) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 1071984262045827104) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3244399) (lf 1153029269094957112) (lf 4630618117)) (node (lf 819750800901554310) (lf 131953073193006) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1026937276964839618) (lf 1044920335231418382) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577781927) (lf 1153040260990173192) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835723) (lf 14228676692) (lf 1153051262549065832) (lf 112711552835723)) (node (lf 1071961176664260774) (lf 8264952079822667284510) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510207049) (lf 747687708499165220) (lf 6510207049) (lf 6510207049)) (node (lf 131957436268718) (lf 1153012773601722382) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 14161436819) (lf 116557896908816) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 1008901980485697582) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568621060246) (lf 1107993270875504708) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1693418338862825560) (lf 8560181045397803286550) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 119307280507029) (lf 9297870665461944008728) (lf 119307280507029) (lf 119307280507029)) (node (lf 1466539) (lf 698140414741495816) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 666607513789169672) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 9076545771971115532324) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764803079) (lf 3441021) (lf 9076897063737167347768) (lf 4764803079)) (node (lf 303113) (lf 123157516910646) (lf 303113) (lf 303113)) (node (lf 40136939708425) (lf 891797948303196180) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 738667307118886924) (lf 15906726091) (lf 15906726091))) (node (node (lf 43433863667727) (lf 918828892922937388) (lf 43433863667727) (lf 43433863667727)) (node (lf 925741) (lf 954849988058923038) (lf 925741) (lf 925741)) (node (lf 12396716473472877428752) (lf 1107975678689460260) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 141303419347177) (lf 675621310113693716) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 954862087250813060) (lf 9297933711458680799248) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076653869361651925142) (lf 8265060178308352278580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493337) (lf 140754334302278) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304224719037) (lf 140748494503968) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269907) (lf 819738700300075032) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 1130531058946473992) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 747672307484590088) (lf 1892581) (lf 1892581)) (node (lf 3408183) (lf 8707755005684329529380) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13356032135) (lf 864780748316999696) (lf 9076843027138708570180) (lf 13356032135)) (node (lf 1417261) (lf 13690847308) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 882790749182656534) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127639757) (lf 9002839847275296391180) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1187857) (lf 1080969474624847936) (lf 1187857) (lf 1187857)) (node (lf 8929043885775664726162) (lf 9297969755648862617644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974708232082422267924) (lf 1071947981182058534) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566549) (lf 7969822183543728963604) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615985488019) (lf 8265006115321614434320) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543157) (lf 954863182198456374) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 140754334580840) (lf 2056415) (lf 2056415)) (node (lf 141303419248833) (lf 972885277557686304) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 35736342749201) (lf 9298239960631389061144) (lf 35736342749201) (lf 35736342749201)) (node (lf 12953575599) (lf 738675560435449868) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 8707601867903835865096) (lf 7047258181) (lf 7047258181)) (node (lf 3342661) (lf 7969822193439333613606) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 9003056034351061729318) (lf 1204363)) (node (lf 125906229502117) (lf 116559775957036) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 85221680873486) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 8707745983091911983112) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 12885450816) (lf 8781695132953935151192) (lf 13624270987)) (node (lf 1433647) (lf 7822194193255813709854) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 138001997414432) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211023) (lf 1107963581577822222) (lf 7584211023) (lf 7584211023))) (node (node (lf 79724123619464) (lf 684626313432203280) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 864786791201767470) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967054535) (lf 140754334187576) (lf 14967054535) (lf 14967054535)) (node (lf 16577781943) (lf 7969732112650693017622) (lf 16577781943) (lf 16577781943))) (node (node (lf 31338296188949) (lf 123155503644696) (lf 31338296188949) (lf 31338296188949)) (node (lf 516147) (lf 1135030259721961544) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 6789032397843495747592) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 1108015258624950304) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 9002902921859335503928) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 12080185396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 1130534357884059662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584161865) (lf 1153049057083326472) (lf 7584161865) (lf 7584161865))) (node (node (lf 112711552835717) (lf 16107462768) (lf 1153056760107286632) (lf 112711552835717)) (node (lf 8781505959233624260750) (lf 7822239229252087496734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510206993) (lf 882795697320525860) (lf 6510206993) (lf 6510206993)) (node (lf 7584211053) (lf 9076626824669780443150) (lf 7584211053) (lf 7584211053))) (node (node (lf 99516071190675) (lf 6346391609265000529936) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 8855392014166615818286) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 972886381565771846) (lf 1777753) (lf 1777753)) (node (lf 1693417238545760312) (lf 1153049058022850582) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 101715094446217) (lf 7527046284777389129752) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056363) (lf 1130493675550572552) (lf 2056363) (lf 2056363)) (node (lf 141302345474265) (lf 7969660047360073564168) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490079) (lf 8560118002699601379364) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617434119) (lf 3359103) (lf 8707755023276515573828) (lf 2617434119)) (node (lf 7046733833) (lf 112163071557696) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745223) (lf 1130533258775068692) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 1098955282677235724) (lf 1941613) (lf 1941613))) (node (node (lf 96216999387275) (lf 1135014320024813612) (lf 96216999387275) (lf 96216999387275)) (node (lf 925761) (lf 9298113863140357341214) (lf 925761) (lf 925761)) (node (lf 12470512450370236071954) (lf 828753601303609382) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 140753663541480) (lf 972858889278324756) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 30238650343447) (lf 783705505234534416) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 8265096207105371308084) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 1130533263338471512) (lf 761883) (lf 761883)) (node (lf 9445872513900345131196) (lf 1071947978161569824) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86441664369572614550798358) (lf 8265006119719660945432) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564735) (lf 1130534357481406472) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 972852292208558088) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 8560262117887677497380) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133852274697) (lf 13087473688) (lf 1153051260133146692) (lf 40133852274697)) (node (lf 7315234853) (lf 138552156323916) (lf 7315234853) (lf 7315234853)) (node (lf 1053954476615417994) (lf 1044920335768289302) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057823949) (lf 8707754992490189996044) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140973577) (lf 112155421147171) (lf 1140973577) (lf 1140973577)) (node (lf 64325255864341) (lf 918828887084433452) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 1130538757541249062) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576213) (lf 1153022669609173012) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671546503) (lf 1008885487811280912) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 918839882334961728) (lf 4362543129) (lf 4362543129)) (node (lf 1728667) (lf 1130537662727225452) (lf 1728667) (lf 1728667)) (node (lf 1157563658807279808) (lf 1107993268392067104) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 53328528744465) (lf 100066161770526) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819226783) (lf 828747552983023628) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 6789149491433807593480) (lf 7852564517) (lf 7852564517)) (node (lf 3293511) (lf 1153022670817132582) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 9002893904764476096550) (lf 90119)) (node (lf 319523) (lf 116558836432926) (lf 319523) (lf 319523)) (node (lf 141300197728441) (lf 1044920335097200652) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241445) (lf 8707610875103090622472) (lf 15638241445) (lf 15638241445))) (node (node (lf 84122371432581) (lf 11543085091) (lf 8707836089169320017990) (lf 84122371432581)) (node (lf 130303739125925) (lf 123159530176596) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 1098963531296833558) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 9076861010750892507148) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1140957193) (lf 116561319460942) (lf 1140957193) (lf 1140957193)) (node (lf 101716973740197) (lf 918828887218683948) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 891813891691561016) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664330421) (lf 1153030366190682132) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 18143619768341) (lf 9298239956233342550032) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107974297) (lf 1080969471202017344) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321749) (lf 1099009161364930670) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 1107994367903711264) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3260771) (lf 1153055656166457382) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 100067235512366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 828747553117241358) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577798375) (lf 8560181037701221892104) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887652990688889487364) (lf 13690830915) (lf 9076861052532334362712) (lf 9887652990688889487364)) (node (lf 61026049777679) (lf 8264925058224903012382) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731087) (lf 138004682096672) (lf 7449731087) (lf 7449731087)) (node (lf 7449731119) (lf 8781388847497343172622) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 95667175669776) (lf 1204243) (lf 1204243)) (node (lf 31339772796951) (lf 95662746697774) (lf 31339772796951) (lf 31339772796951)) (node (lf 16577667223) (lf 1044942876092203076) (lf 16577667223) (lf 16577667223)) (node (lf 7986815065) (lf 6789149499130388987926) (lf 7986815065) (lf 7986815065))) (node (node (lf 31338296188937) (lf 6715326495137909162008) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548459) (lf 9298167936022699835476) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 6124958618387998687240) (lf 6510338079) (lf 6510338079)) (node (lf 3162383) (lf 6789149506826970382372) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 8707908139066776682552) (lf 13221601413)) (node (lf 466983) (lf 131953475846196) (lf 466983) (lf 466983)) (node (lf 12027736542807803314182) (lf 85222083526676) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131957033582820) (lf 1153055654153191432) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 918828891447050372) (lf 774708756708950046) (lf 1153055660998295662) (lf 918828891447050372)) (node (lf 532527) (lf 864777995108745246) (lf 532527) (lf 532527)) (node (lf 7584096333) (lf 1044925283906158628) (lf 7584096333) (lf 7584096333)) (node (lf 7584194665) (lf 7969885230639977381902) (lf 7584194665) (lf 7584194665))) (node (node (lf 117110136316053) (lf 8264852992934283558928) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669479) (lf 8264961099116549947444) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 1130533262130511942) (lf 5973385241) (lf 5973385241)) (node (lf 1711436585663037532) (lf 828752495148040224) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 972861642219094152) (lf 7822203197156533583896) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575917) (lf 882790748243132424) (lf 4362575917) (lf 4362575917)) (node (lf 140752589668568) (lf 7231799291609604079624) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178801) (lf 7969876235535350530084) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 8707836088069808390212) (lf 11208302727)) (node (lf 1400875) (lf 138551351017536) (lf 1400875) (lf 1400875)) (node (lf 4899512329) (lf 140754333892628) (lf 4899512329) (lf 4899512329)) (node (lf 62129722466349) (lf 7969732107153134878732) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911367) (lf 107214061289518) (lf 96217938911367) (lf 96217938911367)) (node (lf 3691421747) (lf 783720898397323308) (lf 3691421747) (lf 3691421747)) (node (lf 1728659) (lf 1130512369261789222) (lf 1728659) (lf 1728659)) (node (lf 16443662547) (lf 6789140490831622602772) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268893331) (lf 7822230214356251344912) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558553) (lf 918834384642572342) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 1062977065811017832) (lf 1827037) (lf 1827037)) (node (lf 210014640652350) (lf 972878680487821344) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 999886538786652302) (lf 1134990677303164952) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309039) (lf 698136016963354636) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 140746615422984) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 9003056033251550101540) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 8781541983078813581350) (lf 1204357)) (node (lf 1368227) (lf 95669054717996) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 1071941932861472780) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547845) (lf 7305739390291907379208) (lf 16443547845) (lf 16443547845))) (node (node (lf 83572078723204) (lf 13087653934) (lf 9076843028238220197958) (lf 83572078723204)) (node (lf 130304812884109) (lf 138553498501216) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871693) (lf 91269867290656) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167116) (lf 738668406630514702) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 139277) (lf 1135039060579942512) (lf 139277) (lf 139277)) (node (lf 103916265447573) (lf 9298113870836938735660) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834406036) (lf 1130531062167699512) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513849524) (lf 9076861015148939018260) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 18143619768329) (lf 98966247473176) (lf 18143619768329) (lf 18143619768329)) (node (lf 864792845495992472) (lf 954875276826345544) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369941) (lf 1130538762775740532) (lf 8389369941) (lf 8389369941)) (node (lf 3326211) (lf 1098997064119549984) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 8707746009480191049784) (lf 4630585349)) (node (lf 100617059360903) (lf 11677581358) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377247941) (lf 891797947900542990) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 8560262102494514708488) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797121270329483268) (lf 1597518) (lf 1153056759033544792) (lf 9887797121270329483268)) (node (lf 131403384938639) (lf 810734799177547806) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510207053) (lf 138005219033120) (lf 6510207053) (lf 6510207053)) (node (lf 131957436268774) (lf 7969741115451901263886) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14161191059) (lf 9664266256) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258007) (lf 8265060175009817395246) (lf 65424633258007) (lf 65424633258007)) (node (lf 16577519767) (lf 1071964473856475204) (lf 16577519767) (lf 16577519767)) (node (lf 7852597305) (lf 7305793441184017317910) (lf 7852597305) (lf 7852597305))) (node (node (lf 84628054252200188107194376) (lf 711652309242986520) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564843) (lf 698136016694919176) (lf 1564843) (lf 1564843)) (node (lf 1843423) (lf 9002650693891923230728) (lf 1843423) (lf 1843423)) (node (lf 3162391) (lf 8707610890496253411364) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3375485) (lf 8781713129760258621496) (lf 1105927)) (node (lf 7046897703) (lf 112162400469046) (lf 7046897703) (lf 7046897703)) (node (lf 4899528773) (lf 1130494775867523092) (lf 4899528773) (lf 4899528773)) (node (lf 16108036324) (lf 1153002877862707212) (lf 16108036324) (lf 16108036324))) (node (node (lf 43432789811215) (lf 783720904101576748) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583686673) (lf 1080950779504295966) (lf 7583686673) (lf 7583686673)) (node (lf 7583899665) (lf 1071946881670430756) (lf 7583899665) (lf 7583899665)) (node (lf 132507192107241) (lf 1153049057485979662) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954862087250813074) (lf 774698305577123856) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 135801968320663) (lf 954862082686779444) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272277) (lf 1130537660177088582) (lf 15101272277) (lf 15101272277)) (node (lf 14020088509751603462204) (lf 1071946878649925664) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 972878684850651272) (lf 7084360455804573614104) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8389107757) (lf 972862740790706184) (lf 8389107757) (lf 8389107757)) (node (lf 876647) (lf 8707538817509052563464) (lf 876647) (lf 876647)) (node (lf 3391797) (lf 1153029267752779812) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 774708755769425936) (lf 1153040265016705092) (lf 13355835527)) (node (lf 15772000427) (lf 15033172040) (lf 15772000427) (lf 15772000427)) (node (lf 7047159881) (lf 1130493676490096662) (lf 7047159881) (lf 7047159881)) (node (lf 139104396091627) (lf 8560117989505461846028) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 783713206245908618) (lf 954870335466537012) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16308936883) (lf 7822230229749414133804) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 1130531060959739942) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 7969741118750436147220) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615582834823) (lf 8264961079325340647440) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655833) (lf 918834384776822838) (lf 3825655833) (lf 3825655833)) (node (lf 1810587) (lf 1099005862830047336) (lf 1810587) (lf 1810587)) (node (lf 141304224686305) (lf 1107986671322202144) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 18144022437905) (lf 1134990677303214104) (lf 18144022437905) (lf 18144022437905)) (node (lf 516143) (lf 698140415009931276) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 7305649318299359805448) (lf 1990819) (lf 1990819)) (node (lf 3178821) (lf 1153052357497307172) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 9002983976757023670310) (lf 1204359)) (node (lf 3557138469) (lf 11543314476) (lf 3557138469) (lf 3557138469)) (node (lf 581699) (lf 1130538755796418572) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 7305793433487435923464) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 12215148598) (lf 1153055658313941062) (lf 9597722763)) (node (lf 1062952877763674252) (lf 7084324430306089467934) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464516) (lf 107762541953056) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298226494919463764140) (lf 1044913185855111182) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 270353) (lf 6420151563962208682000) (lf 270353) (lf 270353)) (node (lf 134702322458773) (lf 7527091332868290822190) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564352199) (lf 1130534360702631992) (lf 14564352199) (lf 14564352199)) (node (lf 974963) (lf 828744798566613014) (lf 974963) (lf 974963))) (node (node (lf 48929945346057) (lf 112160387203096) (lf 48929945346057) (lf 48929945346057)) (node (lf 516157) (lf 1080980466318344264) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 5239505895649074839560) (lf 16980386013) (lf 16980386013)) (node (lf 3383707) (lf 1099005860212703264) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 7969885253729721565240) (lf 2483200005)) (node (lf 1035927981531652258) (lf 138550143057966) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 954875284410613892) (lf 1130531059349127182) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15503777959) (lf 8707908112678497615880) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743109) (lf 15033720928) (lf 1153052362060709992) (lf 95117487743109)) (node (lf 1071952929991475342) (lf 9297969747952281223198) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7583948873) (lf 1130494776941264932) (lf 7583948873) (lf 7583948873)) (node (lf 131957436235950) (lf 7305739393590442262542) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7748434236364146507923) (lf 123154966773776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 1080959575597367342) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108004269683425430) (lf 1130538759554515012) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1693418338862825528) (lf 1153030366324899862) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 101715094462601) (lf 6420241640352802766872) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466523) (lf 85221278220296) (lf 1466523) (lf 1466523)) (node (lf 6510288929) (lf 6789068426640514777096) (lf 6510288929) (lf 6510288929)) (node (lf 3359007) (lf 1153012775078117412) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543626759) (lf 3473789) (lf 1153056756886061112) (lf 1543626759)) (node (lf 860197) (lf 131953610063926) (lf 860197) (lf 860197)) (node (lf 5973286983) (lf 1044920335634071572) (lf 5973286983) (lf 5973286983)) (node (lf 16040943819) (lf 882782497342226444) (lf 16040943819) (lf 16040943819))) (node (node (lf 81605370723237347941498886) (lf 918841537910636588) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4362444817) (lf 1008893184392675358) (lf 4362444817) (lf 4362444817)) (node (lf 12396716473472877395984) (lf 1130538757407031332) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 1153054011731837160) (lf 6789077440436839301140) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1237015) (lf 6715398548333900709904) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 8855355988668131672116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866671256) (lf 1044953871208480856) (lf 123159866671256) (lf 123159866671256)) (node (lf 141304224653533) (lf 828753594659684384) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269899) (lf 9297978751853001097240) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 1062934733338279944) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 828737101985218568) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 8781541981979301953572) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 918841536031588368) (lf 1153049061109858372) (lf 7305658333200028598407)) (node (lf 3020251149) (lf 116561923440716) (lf 3020251149) (lf 3020251149)) (node (lf 5302231115) (lf 1130511268676403222) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639725) (lf 7969876222341210996748) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 18143082831885) (lf 1135012670153392192) (lf 18143082831885) (lf 18143082831885)) (node (lf 1482805) (lf 7527091331768779194412) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 1130534359494672422) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566517) (lf 8560117993903508357140) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546515) (lf 7822338300747308433424) (lf 10671546515) (lf 10671546515)) (node (lf 3825639449) (lf 1008906378532208694) (lf 3825639449) (lf 3825639449)) (node (lf 1826971) (lf 1071986464089030764) (lf 1826971) (lf 1826971)) (node (lf 141304157569248) (lf 1044942872669356064) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 53328528793617) (lf 94568603549726) (lf 53328528793617) (lf 53328528793617)) (node (lf 12953575583) (lf 1130493675819008012) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 9002749773083725561864) (lf 7852630117) (lf 7852630117)) (node (lf 3162439) (lf 8560118003799113007142) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 9076843010646034153510) (lf 1335435)) (node (lf 810742502000967812) (lf 123156845821996) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663171) (lf 137998239006734) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 8781532959386884407304) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624500363) (lf 13087801408) (lf 9003056061838852423768) (lf 13624500363)) (node (lf 3154436111) (lf 9297933719155262193694) (lf 3154436111) (lf 3154436111)) (node (lf 8707854107422429315212) (lf 127553751547936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210991) (lf 6125057700878335901710) (lf 7584210991) (lf 7584210991))) (node (node (lf 79724123619464) (lf 8264825971336519286800) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002839869819446395028) (lf 7822284274044454305838) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577716441) (lf 891820488761327684) (lf 16577716441) (lf 16577716441)) (node (lf 135805928259766) (lf 8560027923010472411158) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48930482233365) (lf 131951596797976) (lf 48930482233365) (lf 48930482233365)) (node (lf 417835) (lf 1080976068271784012) (lf 417835) (lf 417835)) (node (lf 1135030266232471756) (lf 8559919828922833928200) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3326217) (lf 1108016358136594464) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 1153030368606601272) (lf 11074084997)) (node (lf 319525) (lf 112162266251316) (lf 319525) (lf 319525)) (node (lf 1630279) (lf 1130537656418992142) (lf 1630279) (lf 1630279)) (node (lf 925801) (lf 8781713103371979554824) (lf 925801) (lf 925801))) (node (node (lf 774698310208405636) (lf 16107044931) (lf 9076870070726705397868) (lf 774698310208405636)) (node (lf 385069) (lf 8264961087021922041886) (lf 385069) (lf 385069)) (node (lf 7583948817) (lf 1130511269615927332) (lf 7583948817) (lf 7583948817)) (node (lf 7584211053) (lf 7305793436785970806798) (lf 7584211053) (lf 7584211053))) (node (node (lf 117108257235091) (lf 6420178585559972954128) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669491) (lf 8855446057362144362542) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288981) (lf 1130522267014070342) (lf 6510288981) (lf 6510288981)) (node (lf 2072827) (lf 9076861016248450646038) (lf 2072827) (lf 2072827))) (node (node (lf 119307280490633) (lf 6715398552731947221016) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056347) (lf 747682759421771784) (lf 2056347) (lf 2056347)) (node (lf 1153045214564942040) (lf 8559955857719852957704) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211553) (lf 8707691955289546227748) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4764917767) (lf 3383707) (lf 9002902928456405270596) (lf 4764917767)) (node (lf 466953) (lf 12885540928) (lf 466953) (lf 466953)) (node (lf 48933166964745) (lf 1071941933398343700) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792478797) (lf 1107962482066194444) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 87420906365063) (lf 864786796906020910) (lf 87420906365063) (lf 87420906365063)) (node (lf 925713) (lf 8855446048566051340318) (lf 925713) (lf 925713)) (node (lf 1745107) (lf 1130504672680280102) (lf 1745107) (lf 1745107)) (node (lf 140753663525096) (lf 1062930883167911956) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10256524826167014998022) (lf 7822203192758487072784) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3825655861) (lf 8855446060660679245876) (lf 3825655861) (lf 3825655861)) (node (lf 778323) (lf 1130537661385048152) (lf 778323) (lf 778323)) (node (lf 9445872513900345000124) (lf 1107976775717404704) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550798350) (lf 9298023787849274884120) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4362592311) (lf 1130537656016338952) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 1044909887320227848) (lf 1925351) (lf 1925351)) (node (lf 3506491) (lf 8707836070477622345764) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4899086345) (lf 774708756306296856) (lf 1153052359644790852) (lf 4899086345)) (node (lf 4094009357) (lf 14227767374) (lf 4094009357) (lf 4094009357)) (node (lf 1679437) (lf 1130531059885998102) (lf 1679437) (lf 1679437)) (node (lf 132507057823917) (lf 8560262104693537964044) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140973577) (lf 112163272900684) (lf 1140973577) (lf 1140973577)) (node (lf 64324987297813) (lf 94563235069996) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007239381) (lf 140748629696550) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664576181) (lf 7305793440084505690132) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282224791) (lf 1080943082922950672) (lf 12282224791) (lf 12282224791)) (node (lf 532537) (lf 7822338327135587500096) (lf 532537) (lf 532537)) (node (lf 2056395) (lf 1108015258624950299) (lf 2056395) (lf 2056395)) (node (lf 141303352131776) (lf 140750642249760) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 53330676293657) (lf 105563719991326) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 1130504670935449612) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 7231871349203642138632) (lf 6778560549) (lf 6778560549)) (node (lf 3342663) (lf 7305793449980110340134) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293523) (lf 1153029267886997542) (lf 77978150488493595035746308)) (node (lf 352291) (lf 123155906297886) (lf 352291) (lf 352291)) (node (lf 106115624304824) (lf 1130531059214909452) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 9002758780282980319240) (lf 16443613413) (lf 16443613413))) (node (node (lf 684626317392527492) (lf 11544059948) (lf 9002983994349209714758) (lf 684626317392527492)) (node (lf 130303739125901) (lf 131955623329876) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939107644646129676) (lf 1130537656955863062) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590573) (lf 1153051256375050252) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140957193) (lf 123156241842254) (lf 1140957193) (lf 1140957193)) (node (lf 101716973740181) (lf 8855355984270085161004) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 1130512370469748792) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 8560262109091584475156) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 13745439023113) (lf 86871619387416) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 8265096213702441074752) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 1130537662861443182) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 140750776483872) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3309923) (lf 7305793459875714990136) (lf 1089541)) (node (lf 1368103) (lf 105564793733166) (lf 1368103) (lf 1368103)) (node (lf 46734412128261) (lf 1130504671069667342) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257863) (lf 8707754990291166740488) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797105876965343236) (lf 13691805772) (lf 1153051261475323992) (lf 9887797105876965343236)) (node (lf 91277957943849737030778894) (lf 8855220868584682405918) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028197556239) (lf 134150821412896) (lf 61028197556239) (lf 61028197556239)) (node (lf 110620845065368920025317422) (lf 9002749776382260445198) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675923) (lf 98965710602256) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 954858784151896110) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577618119) (lf 1130531062973005892) (lf 16577618119) (lf 16577618119)) (node (lf 7986815033) (lf 9076545764274534137878) (lf 7986815033) (lf 7986815033))) (node (node (lf 48930482233353) (lf 7084261376612771282968) (lf 48930482233353) (lf 48930482233353)) (node (lf 1548443) (lf 9298239993616737894484) (lf 1548443) (lf 1548443)) (node (lf 778319) (lf 7969633025762309292040) (lf 778319) (lf 778319)) (node (lf 3211535) (lf 7305658340891777351716) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074183301) (lf 3539321) (lf 9003056044246666379320) (lf 11074183301)) (node (lf 319497) (lf 138550545711156) (lf 319497) (lf 319497)) (node (lf 12027736546106338197510) (lf 738675560972320788) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131957033582820) (lf 1153056753664835592) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 918828891648401540) (lf 783715955963707422) (lf 1153056760509939822) (lf 918828891648401540)) (node (lf 385041) (lf 8265006123018195828766) (lf 385041) (lf 385041)) (node (lf 6510190609) (lf 1130531060825522212) (lf 6510190609) (lf 6510190609)) (node (lf 7584194665) (lf 8560181040999756775438) (lf 7584194665) (lf 7584194665))) (node (node (lf 117110136283269) (lf 9297870661063897497616) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669463) (lf 7822284277342989189172) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288969) (lf 1071965573368102982) (lf 6510288969) (lf 6510288969)) (node (lf 1711436585663037500) (lf 972867685371379744) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 972878684850667668) (lf 8264925054926368129048) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8389140541) (lf 1130511267736879112) (lf 8389140541) (lf 8389140541)) (node (lf 140752589652184) (lf 7305586267904576503816) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211569) (lf 8560172045895129923620) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 8781623064364780814404) (lf 13355786375)) (node (lf 3154485291) (lf 13690830920) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 85222217744406) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792429613) (lf 8560036924712169029644) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 6420178585566483398790) (lf 1080959579020197934) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 92487031301390908245950482) (lf 8855220876281263800364) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1744981) (lf 972868789379727398) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 7969732111551181389844) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301511) (lf 8264952072126085890064) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543159) (lf 100060793208886) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 1130533264412213352) (lf 1810643) (lf 1810643)) (node (lf 210014640521278) (lf 1044936275599491104) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 999903581552459926) (lf 918817892102406168) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309023) (lf 1130481581190922252) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 6125057697579801018376) (lf 1925315) (lf 1925315)) (node (lf 3506497) (lf 9076843009546522525732) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1153030367398641702) (lf 1335429)) (node (lf 1400995) (lf 98967589650476) (lf 1400995) (lf 1400995)) (node (lf 140750441922744) (lf 1130534357749841932) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547813) (lf 7969822176946659196936) (lf 16443547813) (lf 16443547813))) (node (node (lf 83572548509830) (lf 12080021539) (lf 1153049061244076102) (lf 83572548509830)) (node (lf 846771849111306380) (lf 138554572243056) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 137999849668640) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167084) (lf 747675606019473422) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2214731785) (lf 83572547584016) (lf 2214731785) (lf 2214731785)) (node (lf 101716973625493) (lf 7527082325669036064814) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 1062950677531951160) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1103514964915290292) (lf 1153051256911921172) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31338296188951) (lf 100065759117336) (lf 31338296188951) (lf 31338296188951)) (node (lf 101717040857240) (lf 1080976068271767624) (lf 101717040857240) (lf 101717040857240)) (node (lf 8389369933) (lf 140753864188020) (lf 8389369933) (lf 8389369933)) (node (lf 3416479) (lf 1108004263508508704) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 8781532985775163473976) (lf 1409392645)) (node (lf 127005875364007) (lf 116559910174766) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 1130512367651176462) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 8707836055084459556872) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743115) (lf 14228414548) (lf 8781713156148537688168) (lf 95117487743115)) (node (lf 131404458745999) (lf 810734799580200990) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583948877) (lf 17181138976) (lf 7583948877) (lf 7583948877)) (node (lf 1080995317913796782) (lf 8560036925811680657422) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013723795) (lf 112159850332176) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 8855355985369596788782) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568621060294) (lf 1130534361507938372) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 7852466233) (lf 8560172038198548529174) (lf 7852466233) (lf 7852466233))) (node (node (lf 84122774184073) (lf 7822131139562495524888) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564827) (lf 1130481580922486792) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 1152999579059339272) (lf 15101321375) (lf 15101321375)) (node (lf 3277079) (lf 8781397866791225835556) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 9076861034940148318264) (lf 1543577607)) (node (lf 7046750217) (lf 12214452278) (lf 7046750217) (lf 7046750217)) (node (lf 48933166964805) (lf 1130504671472320532) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976939) (lf 7231799293808627335180) (lf 7449976939) (lf 7449976939))) (node (node (lf 43433863553039) (lf 810742501865848876) (lf 43433863553039) (lf 43433863553039)) (node (lf 532525) (lf 918821190637289502) (lf 532525) (lf 532525)) (node (lf 7584096273) (lf 1130534359360454692) (lf 7584096273) (lf 7584096273)) (node (lf 141303419363565) (lf 9076861011850404134926) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7822230218758660702340) (lf 7527046280379342618640) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 1135006070465953844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368537) (lf 1130538759688732742) (lf 14564368537) (lf 14564368537)) (node (lf 141304224719085) (lf 1098968476816801824) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 253979) (lf 8264952076524132401176) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 1130522262853320712) (lf 12953559221) (lf 12953559221)) (node (lf 843811) (lf 1153003977105915912) (lf 843811) (lf 843811)) (node (lf 3424565) (lf 7969885242734605287460) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 774698305241579536) (lf 8707908145663846449220) (lf 11208417415)) (node (lf 11745452171) (lf 16107044936) (lf 11745452171) (lf 11745452171)) (node (lf 5973286921) (lf 747682760361295894) (lf 5973286921) (lf 5973286921)) (node (lf 132507057873101) (lf 8707691942095406694412) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 783713206245908614) (lf 864791194952532022) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12282388627) (lf 8264952087519248678956) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632900) (lf 1062940781927301158) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 8781397857995132813332) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 7527136352371890192400) (lf 10268893319) (lf 10268893319)) (node (lf 4362543157) (lf 8265060179407863906358) (lf 4362543157) (lf 4362543157)) (node (lf 1827027) (lf 1130537662458789992) (lf 1827027) (lf 1827027)) (node (lf 141304224686273) (lf 140749836845088) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 35736342749209) (lf 9298113859841822457880) (lf 35736342749209) (lf 35736342749209)) (node (lf 516127) (lf 85221546655756) (lf 516127) (lf 516127)) (node (lf 8929278100447367282850) (lf 7969732104954111623176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195205) (lf 1153055656032239652) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 8707908129171172032550) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 112161729380396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 140754333827084) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 7969876220142187741192) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 13087719478) (lf 1153056757825585222) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 7527046288075924013086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990904631520952460) (lf 138001863180320) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007367613317292) (lf 1071934784021987342) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 79724190736521) (lf 7084234350616960499728) (lf 79724190736521) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 819750794927980590) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577667283) (lf 1130537659237564472) (lf 16577667283) (lf 16577667283)) (node (lf 974903) (lf 972859988789952534) (lf 974903) (lf 974903))) (node (node (lf 48932092846103) (lf 10201186328) (lf 48932092846103) (lf 48932092846103)) (node (lf 499763) (lf 1135023662652096584) (lf 499763) (lf 499763)) (node (lf 14832804045) (lf 630578716770140168) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 1108013059601661984) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 8560181064089500958776) (lf 4630683653)) (node (lf 1035923583015338118) (lf 100067638165556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026932878448541828) (lf 1062934733740933134) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266164902) (lf 8781695088973470040072) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112709673787525) (lf 15033172035) (lf 9076897090125446414440) (lf 112709673787525)) (node (lf 1071961176664260750) (lf 7084369466302363254814) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5302198289) (lf 828752501791981604) (lf 5302198289) (lf 5302198289)) (node (lf 131407344877742) (lf 7969822180245194080270) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220629) (lf 131951059927056) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 1135002771931119662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568620961942) (lf 140750642962500) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1693418338862694456) (lf 1153040261929697302) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 119307280507017) (lf 6641602569237720039448) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056371) (lf 137997836353544) (lf 2056371) (lf 2056371)) (node (lf 12986944728738600517664) (lf 7231790284410349322248) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3408159) (lf 7231952429390097743908) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3506557) (lf 7969885260326791331908) (lf 2617368583)) (node (lf 3825508361) (lf 138550679928886) (lf 3825508361) (lf 3825508361)) (node (lf 7047028807) (lf 1130531059751780372) (lf 7047028807) (lf 7047028807)) (node (lf 15772246187) (lf 972854491231813644) (lf 15772246187) (lf 15772246187))) (node (node (lf 81605370723245044590043142) (lf 1080971124496269356) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7583834157) (lf 1080950779504345118) (lf 7583834157) (lf 7583834157)) (node (lf 12396716473472743178256) (lf 140748495478820) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 132507124990184) (lf 7969669061156398088212) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 17044108140563) (lf 7084333429808762830864) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651826838) (lf 9298077846437966217268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 1130531064315183192) (lf 778333) (lf 778333)) (node (lf 139104127525053) (lf 972868784883023904) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1302559) (lf 864774696573861912) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 1130533257969762312) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 882780298318970888) (lf 1990885) (lf 1990885)) (node (lf 3506487) (lf 9002902910864219226148) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 107212048023568) (lf 9003074065242245660740) (lf 1122313)) (node (lf 59926403964965) (lf 123158993305676) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 891797948437413910) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 8560172032700990390284) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1140973581) (lf 112161125400648) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 819749695416352812) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530437) (lf 1130537658029604902) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852433461) (lf 9002839851673342902292) (lf 7852433461) (lf 7852433461))) (node (node (lf 12282159251) (lf 8855355968876922372112) (lf 12282159251) (lf 12282159251)) (node (lf 466997) (lf 8855446061760190873654) (lf 466997) (lf 466997)) (node (lf 1728715) (lf 1130534364192292972) (lf 1728715) (lf 1728715)) (node (lf 141304157569216) (lf 1062957271447273504) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 53330676293663) (lf 95668115193886) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819292335) (lf 747682759690207244) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 9076536749378697986056) (lf 7315693637) (lf 7315693637)) (node (lf 3211591) (lf 9002839861568947552294) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597579) (lf 3539297) (lf 1153049059096592422) (lf 1597579)) (node (lf 1026919682631049378) (lf 131952938975276) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1728707) (lf 738675560569667598) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 9002893888271801679880) (lf 7986798663) (lf 7986798663))) (node (node (lf 7453250302387237781643) (lf 589891) (lf 9076843038133824847960) (lf 7453250302387237781643)) (node (lf 7449468967) (lf 6641611579735509680158) (lf 7449468967) (lf 7449468967)) (node (lf 1062970472097415308) (lf 138004279394336) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856700463) (lf 7305649321597894688782) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9731948684) (lf 8855121781696298680336) (lf 9731948684) (lf 9731948684)) (node (lf 9002857884217955877012) (lf 8265006131814288850990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967054487) (lf 1130512371275055172) (lf 14967054487) (lf 14967054487)) (node (lf 7986913385) (lf 8781388851895389683734) (lf 7986913385) (lf 7986913385))) (node (node (lf 31337759285257) (lf 138548666662936) (lf 31337759285257) (lf 31337759285257)) (node (lf 11584834534455200006170) (lf 1135019264605536332) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826911) (lf 8707493781512778776584) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 140753461166112) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 8560262128882793775160) (lf 13221568645)) (node (lf 3825524773) (lf 12080234548) (lf 3825524773) (lf 3825524773)) (node (lf 12027736546106405347394) (lf 1130538755930636302) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 7584161865) (lf 9076861008551869251592) (lf 7584161865) (lf 7584161865))) (node (node (lf 918813498284261508) (lf 16912769148) (lf 1153052362329145452) (lf 918813498284261508)) (node (lf 4362461229) (lf 8855256897381701435422) (lf 4362461229) (lf 4362461229)) (node (lf 6510190665) (lf 891802896575283236) (lf 6510190665) (lf 6510190665)) (node (lf 7584211049) (lf 7969876223440722624526) (lf 7584211049) (lf 7584211049))) (node (node (lf 117110136283283) (lf 6715326490739862650896) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091751) (lf 9298239972726016966702) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 1044943975603830854) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056435) (lf 1153055655092715542) (lf 2056435) (lf 2056435))) (node (node (lf 119309428007061) (lf 7084333434206809341976) (lf 119309428007061) (lf 119309428007061)) (node (lf 9224227824150015983770) (lf 1130494775062216712) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709958095064) (lf 675614713043927048) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195173) (lf 9002839860469435924516) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 9076689904751377694788) (lf 4765048839)) (node (lf 860217) (lf 116561118134336) (lf 860217) (lf 860217)) (node (lf 57729259986953) (lf 1130534358286712852) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478765) (lf 140746883858444) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96216999387271) (lf 95668450951214) (lf 96216999387271) (lf 96216999387271)) (node (lf 7583834129) (lf 9298239963929923944478) (lf 7583834129) (lf 7583834129)) (node (lf 16309199059) (lf 882796796832153638) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 1098959680723746836) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256632912558071889926) (lf 8264925050528321617936) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 31339772813337) (lf 9298167918430513791028) (lf 31339772813337) (lf 31339772813337)) (node (lf 778267) (lf 1130538760896692312) (lf 778267) (lf 778267)) (node (lf 9445872513899808129212) (lf 140748628738080) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572064459407374) (lf 918817891968155672) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 1130538755527983112) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 1062924286098145288) (lf 1990887) (lf 1990887)) (node (lf 3522875) (lf 9002983975657512042532) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4899151881) (lf 783715955561054232) (lf 1153055658179723332) (lf 4899151881)) (node (lf 7315234829) (lf 15033172046) (lf 7315234829) (lf 7315234829)) (node (lf 7315497029) (lf 1062934734277804054) (lf 7315497029) (lf 7315497029)) (node (lf 139104396091597) (lf 8707836057283482812428) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2214731791) (lf 954875284275494988) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593337380) (lf 954857684640268332) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771141) (lf 140754334040102) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706483601589) (lf 8560172037099036901396) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12282159239) (lf 9298113855443775946768) (lf 12282159239) (lf 12282159239)) (node (lf 4362543129) (lf 8265060184905422045248) (lf 4362543129) (lf 4362543129)) (node (lf 1663131) (lf 1108015261108060268) (lf 1663131) (lf 1663131)) (node (lf 1157563658807279808) (lf 972886377069330464) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 53330676293649) (lf 10603790366) (lf 53330676293649) (lf 53330676293649)) (node (lf 4362543137) (lf 882790748511567884) (lf 4362543137) (lf 4362543137)) (node (lf 15906709733) (lf 7305658325498614562824) (lf 15906709733) (lf 15906709733)) (node (lf 3457357) (lf 7969876236634862157862) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p32640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a32917c6e30e9e1c22916c271077d1d4e3a9870aa457012421c52298d721912913c629230d489631186b6a423105490852238012006430684ff08714886280814aa43f15c424a521d8bca1ada90dc51f0a32160229bc5e50e1114d629a856f0a6d48660399164a42f153c90ac4dd0a65484e30684ff109d1ad620c86b4a423187c222520f836e0d5e031808c86ab0d541d58356818300e408b80c0a41b180432447a990761ea2905c00d00120602190c06d08950c7619083a3063948262c892078b5a16fa8a2c073228948160b585b10a65480e9018b4b079a2ba2901c3c707860f14579520183563b640d08f648357067c0d58eda86df0dbc38651ffa3fe48047a482571ecd480612d82631e8947fe6ee8dd504b23742388c20b00860872386c38106fa273234bc7110bae1c32349c6970baa1a4a8fec5950eda170a5c4c6f50dee2e228fdc7770b8913ee27d8580a3f3025405e51f78dc61c2a8fac6e30c1a1c2a8f9c6b70dad47c62ca877684770fe41fd823aa3df0fdc1a751ed8ba6175435751eb8a7a26628f4d1e91d021cb473e51e98e621cbc74151e78dc644828f2c09501cd030604a80c0a3c71cf43bc51dd8d161dd2098c1d1026216023f5c3f322b1171e3af91dc8b8b171c2b285c48fbf219c1cf87eb0fbd478619991df90c21f5642187d4a3bb266c0f68a06a3b7174c35751d9a3b2476c0ff81f5134d476e8ec89b103e6276a8ecc1ed03f607e456351d78e3a0d3429851d5868e14c2208c41103fe07ec4c851d38b5e16fa8e8d1d103f207cc4c351d1932207b44fe51cf812a02fa26fc4df0dd9473604a80e8a397083c1358024a393188c35651c787e6101a8e2c0170bdd42a63108443882a110a821d0a90e5a1cac82150a9a0a61cc485451c3882a017c22251c185d20efa8dfc1011b51463e0db918ea37b1c8c390903ea37701240a551b9841a18bc2f7497f811a25a60478061023d25964bf89690de625924bfc6f50dee25fa8dbd1af10011fd63fa88490f2d46d623884571795318613482b085ef345c17b8c60a36713bc429880d90862032427c419007e10e2373c5ef0e7e1b9c2c0478f909e1e3c40b85b69083214c39b87918f2221028d8c5890e8910a62098428887f105421f51af90921fd28d6d1ad1eb208f47a451ad84aa09247a151ab93ee07c44c551a994b227fc0f78992a34f018c0444ed5833206340d28ed4a34b0ac43584bb1a34a2ecc0c28bb0a34b06640c68c42a3470f2c3a351a18c46190a8cfc20d0c5e17bc00c8238a33b1cfc8ce45f3882617cc2318428a33b1b942c04e49821a040c724519b8e0a1d72063c1290295030e061800b018d1fa61fc87e8a333073c1f3815b03b5465e0e783eb01a6077237dc7010df617ba8cac3cd0cd21d2a8c9c81b103a1f9a0f3c1d103cd46464ce81ed14111d7e0fd81f5130d10464cd81f914c1054e2cd875e829b05340068152814f1204053440f841600f430783110445024620883a1081d023e0488009011d463e031808e8f0f012421a4785800e1e1c3c2518d8ed2462e86b88148f63210c3d851898c0610ca8c3c20d068608e28c2c6290471460e17883bea303165c24d517f85d20d42112c3d707b208928bec4190416012c012517b89ba16028bcc609091e10ca8bbc609091e10ea8bac269051d20be424882e987330ec61c8580a2e7184402584368f7f212c3df51718c4e45b28b7c12b077d027e0ea809ea283026c07447b5a2821ed28b6c41b089545ae31686350565459620d9164a2bb45743da51698d320ada8b3c6510d59459631a844aa2c718cc11c5161841a08ea8afc1290301457642e8814a2b704f40a18024a2b309a415b51578b2e142a8aac20d0c6a08ea8a9c4dd0a211e8e41d87a2a2a30f4c206482d907620b28a7c59514f545363718708a297164c24b51498b2a0f5c8a3c73d0ebd1fbe42587eea28b18d411c5143a1c2205a8a0c85d109944fe1e8910ca27b05ac0e5513b83a2075407451398dea0f2c3a451378ca21a3a89ac7cf1086214a899c62b0d59216e42d885d0f9544c613482b2a25f174c38e512da25a1cac3968f64a25b3d9c3978f88a2571ca47cb464d8e4a3db2325c64b0ba61932894cf6b1f1a1cc47ca51278bbe179435651258ba6175435651238b4e439a890c62b0e39447e311864aa23b435c426511b8b4e1a6c3b1511987a2101a88bc38921a944561cb8332a2270d641d982baa223083c10883bea21f442c200510d84d20a52885d0d10ed1442639187211ec9441e23c8580a20b1cf41ec868b0ec1440e390871f1f114406030808b001603a287fc06901d11e563ca87d1066543f68778400826304c40f347cd90a21f3287dc41d083e160287cc0bb04320a5a87bc30521e143d617490f0a1e70f1c53850f184d20f541df50efa1c21f92876c14503991fa60e8816903cd1ad6306843881df034c07746b38d66177435a40ef8d3e3a5a076c0ed002603ba3c9c7930fd143ae34e87170ec9208634d85a70e2e1d8a3c1c783104217423e1c8390f8543a62d58768a1cf1a6c3b450e5825200920f4c1d103d1438e26e850ca1c3214442750df8fc6437642e87b4a1b716a40e7869b07de1da40ee90d990ca1eee40e87baa1af217442d50d5879e101a869c3d50521434642d885d0fc5433e0e785a507c2076a866c4770929432e32c83b90b01) (ReplayFast.packedGroup 6 0x16fa4ddd07904263a14149849904f212044dd4d7d836a0d5a003cd7d000d4b5e031808a9afb018c6c08d7f258e3fac01e92d1209e097c1228d7ca58f095411e825121624084913904e800f001c7428039258e4b2484852c7a14a4b1c79e52d580722536030808a800f42940038ecf00c20284045803f007a41e47f5829304f211844a681091f3535f68588325204124ee0ec8920864b18a4302827d847208dc11190f5044100be3088222800f023c07b80c901423cf40038f0d007606ec7cd904f07fe07644378941005e09d61e88407014b0eb414a402f81ee3cf47cd81d907fe25040528feb019235f4017827d04ea0c9488b821c864b0f6c1f983f1127a24fc15083250fbe1d92437c5b103c9029607b80c90142084c13c8293005f252c94d893a800f03dc0498f3d00aa0284093802f25aa3fac149820304f221bc05287a3000d4b5601e808b00ce14d2969c61104414b4603181b5010d4b3e01e821ca59b4a0485e52cba4da4242964c06701154b1e0aa853b093f10f429a4499893215a424f52c58d061b5a961c2ad0c5e4582412c2ad10494b061c38406a57f0fc4204525f80661204894c4d1100620043f791af2251494e02c925f0542494a95ec2e9062d4aee3198236a57309c42f752b7826a0092283c50708754ad62ee868c81af015406b52b3a51e17ca02bc29d0206015c0498033090203543d387a50f42200405482d309a1139e311923281af076406b442b89ce00dc21540a7806e040404980a6a5630fcc20552af8b22142a956c59309294aae01c811e827f04fc09a45f3806617ca2fcc5f908554aa61d08358a54f00fc952c603086d4a8e2b885c2a5430194046529f8c4a192294ec6230c914a6e1fa81e2a53301940454827904e3eec1248fa4971b13b45c652978b9210a294ac577092d2e465c8924515954a4e2c98497252315c42df528f900a1fc2922c5af03c9475e28386b4a37b128c49851b78c4648fa8cdccbf19821602889c3f7222544b62408428a25310a42e48442a1971b343234fd5892e299a752c1ef132d135626a805e9d3f185c221485d8c2e1b2c22184d5a36e13522f9c4810be521463048436909720ec32548498da2192a421c8291d3e12947ea483b8ee6024241cc5af03d120d631191669053128c2508ea4904f097c1228faa904b18bc11b481d8316491240dc63323ad204e030916c90231d04865480fa25a44a21b7c3fd06dd06ae38f91bc834b06940d548098e7a466a0eec1cf03b9085e101821683bf073c0ef41db839e076a115c2050455111620a8444888310542204447882a111a3f0c81d10351ece40e87b28f1b1f843c6479d8fc21e723e4c8130f911e2e409878a8ff7204c3fd47ff90721ffa3e7c8430f9d1f6e42887da8f1321443c4456390ba158a3e8c85d0fa10b9e41a82e6900b20ec40247a190961e823c0c8490f01174641485d0900f209c2e847dd904a17422b1c80f0ac51f6e408856289b7202426d47c9900e136a1cfc7dd073d1e263ed839e85cf1f2417340078f12001a3c0c781000d1e2e3c580068f1b1e34003525f80b2497a904c54d241142a60e0808e8643106c190423b841a08ea26fc73f09bd017e02f90a882a71cf40a951978b52465a3c3c4190f0d44661f99118844b082c1125179883245e28bbc41922ed462620c9188a29f164c8a7413583a604d2376c73f0dd908de1068236846b083411a447b883a11ea867c1f7219d088e1058222843f082c10f422184160882119c20d046510d620c84348877106421d46598e8219623aec73d0eb91d6e39e875a8eb31cf43ac42f384220bca10ec20b043907960e881e483d707440f541e383a2078a3b0c73d0ec110de20c843688671064219434d80de0d32913c06f244d45560399154a2e710648b951058b364412946c05900be3a72945c3b3075a0d42944c38f079e0e42943c4dd0a5d1ebe0b080248533172c353429385260e9414c47ab8f5e20d43d552858c6245b2941c067250318b48b6527f8ca21a32186c609061943d61fb90f4a4fb019440547c18fc21f0293dc479093549e619c83bea43b18ac90e9120a4ef00fc9075275813603aa8b1c087001603aa1a6c20d069a458a91cc20d068a18cc11a480b841a48e2282c851101513ee28284fa8857104c215527387ae0efa917c607245d45161068343228948e63199238a4e301240635269837649a2418c6a710471744418884b104549be2cb850ca4db189c225c41b00ce112a415c84b10551e9642487a4906720ec419526b837a49a601d808ca457180c280922aa4cf09fc05647d990ba1f641cf52658c4a19242eb871ca4c70f5418f52618bfe19443668690a4bf186c25484428a2706f4289525d8dc61c7292dc20d228949660d7808ca30b08348c245138076021a287c50f0ace144a92bc6d1234110e620c8438a4ab110c929c0d50f521fe2928c3b30561493e32285ef04e21aa415b524d874a0ac2925c629247d491601b84eb024e10ac0af87ed0f5b21243d6430d88324912183c30d060e0efa924c64f0cd5491e2f085e300490cee19d83bea48b01142498436892312442458580a487014c9084239841a08e2920c627247f180c324523d8ff61a9c4098836a4770a7c3535239868a08e291bc413005a10aa91ac6cd0c461ac2919c6cd22cd48ae20c922aa4631b3435845378a6e)) (q (ReplayFast.packedGroup 6 0x14c23e1c53b224e448429a42a78b560fbc3eb83d1054e102c206809107e60d6c1c4936514950a9e9b482a70fae1f0c1c3838914964d9c53853698ede29ba3e1ca710f860f4420383f114964d9e2d5931d10be438453693618b1244e451d47c387a2101c1f88a4b14e20f4420383ab0b560fbc98e871710be218487087d50f224d843e18a6d0b1229ac0a2831b0dde1d241cb836b04520cc29b0c6f314da14f41b58736854f16ac1f787d707a20a9c205936114de292c41d840d06b60e241f99365947628a49b1c2e50e2e08a419887d510c24c729b0c3d1054e4c949afc2c914514d5e2d685510b812d9e38b853b0e6d0a9e2d583ef0fae1dcc153838714de4d5c3b487670d361c5c5b353578ee21dcc3eb82a7070e0e24537835b10c21e445388a4b14761c5c37a935a90c7020c07842a78ee629bc88c85ab07de0a9c9ab8768854f1f0c34e82a68f87446451442a78ee20a9c5384399a522126a153d36110c61f0c42f90e107de0f449b1840707560eb41f882951496196c9af811f0732032411482a6a6c3217c87083d1080e0eac9b08a6701724d8a9afc74b0e8e163437786f526bd4d8e166892ca6c3163c33091390e8a1bbc379935f94d628ec9aec14506354d6e31e8734a6b301ac01253578d3a1a6c5924b4d8de61bd45a6535580c203c23ebc7d713254d4e3409146a6871bcc88ac71726524c723ebc18303e24d049a191a9222a1f5c536534986da1c5c98e86f30a8a4ca23ebc773081a4c941f8883b0b560fbc5148a4b02b64d443eb87bb26914d46114835b0e2e0cda9a7c06126214d36341934781720a5288ad115017229bc536859307de16ac9a3811f01921da442f886521c21eec0ef815b149616b490490d50b8629ac51d877114e24d2e2c69138a22b299c5368a6f268e16ac1f7876910be218443290e10faa1eec9a58091080e1dc41f88a711496163c330815b06da1c5c88a874aa6970fbc1ad934b0ee229c42c7866122721d2c51d839721aa292c0ad871706654d2e2d583ef081a4c941f88a291496056c9a4c1df01a629a29a3c69b14d14d161898696a68707b4496534187a246a23f4c5af0fd14cfe1e99324a6330fec98c533d87de1d9c99dd0d903b94ce63528768a66f217c996d0e12271195e9968a80813b027432b847aa66b0c7c999c3b305214cc62c686f30e914cbe38b90c6a65b1a94519532ba23a1d22994c737264f1e44430532587e61032991c3f3056d13e627c8580a6431f2c86b931ca63f169c98ec3e926371c5c3b353178b5a4c5a98cc0e110714c5e2a685c0a62b038415b53138f22214a988c03d01194c3e318844aa61b183c10f530b90a61e4439d530988f61602983c28f04da1a32982c50d0a124c0e0248850a603179434650d587e20e0c86a52ff8a061a5a97ec04704394bee0aa871306a54be6302821e88170fc41c3840a9223246c48a80d312214bde30292f5807a0882979c1710119439603490e4a4e70ba4939412b82560bca961c06b25854bc62d881e6a5df01b494045f989da17e2412c06b10494bb60218220a04318448104ecf808e3b3a974c5b103d14b1e0208150a30f01bc8c351d7802a0522896c0470c1e0c5411150b1808a10d2848c611009610ea83cc3f1222d413e2f285d50e1d408602584389fd7146c28a85809f370c8c92d4f3d88fa45ca192c04b06493c3602491d69d9f1814742c30f044538fe03891709aff17f489649bb88ee19623c0c2e906a5001e3c08007216125fe191838a8feb189c32440078fea3fac30280071c7e091c81086290c911fd600382531c7d1e7e03991708f03001c1308e3e820f18d411b40578c36014c01484a1020e110c3fa8080800f015c01c80071afe413c0e0808d011e483c026806700ca01840798f3d212240847678f9b0c420a7425180d70f521fe422342038382023202bc0071afe413c0e08057007e25fa02bce85021a4b1c79e9079082600cc24089bb1d9e024c02a820300ce01948489021089a128c02b4203a58e3cf474280071afe413c0e09269011a3c3401e81271fd6080c13c87810f3e02a24ddc0071afe413c0e092c71e7a0184934808d1f363c3401e818513763faa963c007241e00f49638feaa34f06dc8d34d81822e022a6bfcd7f04a23faa6bfd2e91b0235fc965824520414bae01e808aa5d3097c85852e780c2045c0db8088a5cb00f490752e38c1e088a96dc2e907ee0d4a42ec5650a65001e003806710ba3fac01e92db04464b762e9916ca5b7001c03392db216221747f5803d25ba0232970c5d304414b7e1ea910ca5bb097c124904f20420e1492d52dba4da001a966c0b9093142960a290e29723059409a40079722424485284551afe360442e8feb2596408401e80071d9e018404690bd048a413a85ec1b50a69001e6bf8d8110ba3fac96590210c0a424400380f3214a128c7cd85b509aa1ae436186470c4642f2965c03d00ca0c92860c60504412e46858885d1fd6429439590c10e62103c827485da14a001c42e811704260a4c742827925964b6c5c852cb80c24a048b890bd0d8642c436b846d1601217642e8b91a58e3cf242ececf214a3e6c42e90b1259a2e4422a92ca972316d40ec815517214b3625192ca90bb001c0798ecf00aa42947cd85b503b20554236885d2122019c5c884a525992176251885ca5b7055429a52d98ade) (ReplayFast.packedGroup 6 0xe9c1dc829527dd4fc61f08400a7df074c0ea8887111200929f6d3ed047a094c5de53ed9966091c5dc53eba7d609541248cb2a7d7331411e8ceaa7cf074c0ea8c0927ce00941058cc904f20e9c1dc8295110d4f9e1d383b9052a4f9c67793eb047a33229f5c5d904414f9e0e981d5041a00942ec93e718124fac1108cc8a7d709e444453e7a7ce15b42bf8419093a09ec46a93e9890611fc5ff53e78bb24f9c13f8888a7cf08845f9536784f62fca404c59907ae202233dc1ff26cd087e188821e8cdf19bc33d85eea7cb18243038508a7c7162487e874aa7c3083c10682b0a7bf07f448753dd82ea05ec01253db8a6a14e426e8554a7b309bc15b46798832107424a466d8cf219b42f753d78dfa1c0c2f753d58b464dbc8c585b6a7a70fe42d8817d03cd4f3e2ef85d30e1d4f261fc816903c54efe2d8816b03c94eee2d8816b03cd4eae1fc817903c54e9e0ee915da2ba16da9b3c1f513f94d8622684651c194656329847a9f5b0fbc9d54df39be63f841278fac857301b429c42b585720eb415a4b978b0e46524f1c67f09290a9e4f182a7172d4c8694582b2972f28541678a5896d31bd437b8b9693c70a9c4ff89e327762da4537877327094c6e2ca93a696d34f245b483a307420f3c538936714960e1c53685a526c2213486b83ef277d2da69e48a1516d20fcc15e8a28973718cc11a4b69a582101c88b835b14760f2498d8b9b16d21bd42d582e5042a4c8417f531b94964f3c1e483e705ca4c6c10a82fea6374c6c3e553d18b1244e29e7c6f514e14f2650a8a6f07a64b040e7876f01224c94206838907b628ec5148a4b079216ac9e453cda58604829e5c4e502694efe3b38713277d4f2613387dea78f00ec04553c587a6451a9e1c3d30ee210329ddc2a727754f06035823289e313c442953bf82e20d4a874c3ef21d14ef63ba8090a7770b4c50a531ba1ae4c6a9dcc6b90ee94ede1e4821506ee0c0a9dac3cd14e14ece3058220a75f0fcc88b53a78ee2451a9c0c58f0e951f7e38b82e50fbe1d9a9a8c22d071d04ae374812a93c7278c4ff82a7274e28549a88a7107a61dc499282c314514d469d383cd26a2217c870933126fd4d468738a68a6870f3c99249e394de27fc2d582a7274e1dcc2e2883b0a760d6c9d785830b2a16449d983cf07064c94525935113ca4d0c4f1535186b60fbc0ad8a1514e228a438b83cd27024d429d9ca3b029a1a5c4c98a7114d61bd49d8c1391e214ebe4ff93a7275b1dcc9d053aba1b2077a8b4c0c922d14ea6305821ea74f264c0f88a6ca26b44d417f53178b224c5a9d2c38901214c6e2d1931aa747163c8ca53a18b5a170a278c80d09e14e7e11691eea73b1a5c855539b8cfa4e6633885eea72f0214091539587c61d9a153c2a713fd4b061f892c0a7031f4c3ea87d121c2218441e874b0eca1ce432d86990c721b52422c7e110894dc686b936f8b464c724bfc7170e6d0a9e153897f14b14d4e1ec9352a6d7164c2df5207816a4dba8d4d0d721cf16a41f790e692ff25fc15391a926d6481c2a8938114761bd49b88a70a7034dac2a886ef270229ac3798a710b5a4e4e2ca85bea7030df41ea936b028a0c6c17182e92701481e153936b23521544903537b8d3a1da29b7c0af0049481e1f082a723524dac0f9892d26f628ec9c98a6907aa4dbc9a990f3240d4dbe2e28a6f0eee16541cc84af14cd481e1ea935314e24dbc535858d0e92213486b92070ed24c742b5856d0d4a292c87a8a28a72716a4534537b854e4dac8d4937b27250e6605c868b07314e4e9b78a6aa6f70a9c9b591a90aa20a9c9b591a907c24e4c2b385650b2a29c49a5884d21ae16ac98e876726f6292a9c9c2a7240e4daa9c8c60908714e069c08a4a92ff0a9c4bf936aa6830b9437c87c292ff0a9c8d4934112fe0e5c9b685830b2229ac9c8859514e14e463798749271f213486b93898b564c72989c58d0e6e4c4c3a4497fa7124d041ad82a712fe0f549c0c551271e29bc0f9892d23f616549c685bf14ce15c43459380a71f0f9c9a98a710b561c5c98e88610faa1e4419882490e6a48243798a6a92ff4d04153897ea71b12bc534538b8172048a9c4c2a714b14e1e11383308f870f2c3e153858aa217129a9c59526a54e0e3068436a6fb18bc11a537980d60ada9a0c2a726d64de49a08a5907b20f541f08a4b14e228ec37a937d0c7a29bc9b78a6b0d2e4db49a5884d21ae095413093830b76070472253838c720f6453883d514761bd42d587690ece1a6439286d705123f7a9b7c59126dd4e0605c849aa6fb4df49bfd20914d54df65388a3b0dea0d6c9a5936d10a6159c2b287910e761cd429d937b8e2605c42995379854e4dac1ad91a926f215ac2b685830b22165452c90f3149629ac538838514761a5c37c874910a61f3c1628a2904d20fdc1df82e306720bfc1598255047a406c4249024a6f30a9c9b5936d23514dde2708134a6eb08b406f82b0908f1e4c42353538eda4d4a9b8d37126e71db42e2537185b629ba9b7c553240d4db62a89206a6d729640fb8a6ca6bf213489c47d7851e182c11147c386021f3c4298748854f1f0c153911926bd1f0e3eb838714961f5c1c4838706b61f0c153536987a24c923e1c6b90b560fbc51d82e50c7a1c5c9b187671452218413483f30faa1e4419883330e72089c0aa82b305624bbc3e1536589ba))) (q (q (ReplayFast.packedGroup 6 0x3e6c2f2825d043d17264128cde843f014c0ea81d322fa00a410f85c91896314402f8443252e337a628c4a10946139c2bf83b90aea0ebc2b6857b03aa0744159940298973b3c02981d503a645f401485ff244e503c35c86cd0f36497c2508c5d285232023cdcd2d18a231cc0c380568b933b3c02981d503a645f43f9879d0102091c3cd880b0b924844699479b9896061c0d08c6f19ce14949218cf88b93014c3f9879d010217fc31492270b921284a0786cd283631722e4d2292251087e02981d503a645f40148d01048e336c10f88030b921fc43d18811184a209468987978d86128426845c983aa074c8be8d0108521724222421f8fde1e8421488110b92309422188250942344a028c02902261794a04815f1f3617fc2bf81d30ada0754139827900a21e643cb879b0fde46bc402825d196e45f424b926103aa074c8be93ef008e334c36184d10942341468e8c53043e17e46a54cd39a5a317468985f9043e361265bc57f0aea15b42bd919b196e014c9f6880b2422334a028d40902be3e6c7ea805300a2013c6718c77244e09746824fd584f200a4089940902be3e6c040824704ba3f546718cbf1a0a489c7678c77030e314a7eac2d3059e0af412e8279022650240af8f9b0bca074c0ea93fd09a220048d784430c363f548be84e719994ff616982cf057a0974123827903a6075425084a31faa45f46598ccd27fa0ab460f4fd584f209cca04815f1f3617942bf856d092e49847ea8c5d999a344c7678c5c9fab0ee41d383af030e28ac52d8a790da61b3420482b3244e32027cdcc0517a234fc7cd84590afe074c2b681d504a633148be8fd49f37074c0ea84811f3634920afd40903a607548b88bd102be3e6e8be87ad84a633120afd40922e22f4408981d503a6106ca0b820d004a009c692846504a633140238c550f5a31ec7cd815e8f5b4514685415f809e049c0c380810f2e1eb40af5429809e061c0408799284f1e840565425a83a1912a11c28f0d2550861538beea83f4a7c299541d8da62f82a0dc1871901506613c8afaa82f45c4a04941597a2091c6754d0b84ba342aa09c2b327e55046014802d17fd503e3148644a81b094c12e8cb6805700ac0148bf2a8172f242288bc4a81350240e981d5281645f423884631789502ea04847128015026130940b17b21b04a048bc5175217cc240810d0fe2201426884a5175a048c89d5253812603dc2549252a81717943288be10d9e09245de862f0d5950260e981d522fa500612a8bb8888b014c22253fb8ca246e29fcc3450e394fa610c828ea7cf1204453524783a60754923536787720ebc0ea81d10c4618a415980f0a49f177434a4d698bca2b8e2ff86488bcb4f9c1d383b9052a15fc2b685e5181235a424e8d2915c62f5401e9367249e350c240844d15f5493e2f293e71ad234a4687917108c63592687c1d1054e3282571c5e5074e0ee414a93e7001e004457182611ac92b8e1298cc90c0a15fc1dc83af048e09746778d0f0c5208dc57185ef0cb220949274d69809600fc6648c1184a62f52408c09301ee02a22f2c3a707720a549f388110bca304413f857f0ada35a424d8483021a4fa29fbc44d179135a6608827f007e00ec9fb8d6918a232540848923010a262411e825104aa061466f8d011a4a489c63953f78ada15fc01f849d27f130465d4803f007a00ec9b38bf304aa3014311920d17d22fcc5ff83a70ada0ed42bd8c11063e14449fd45e5a7ee2044a038261180a188c60293e7001e00441d383b9052a0ebc123825304ba2fdc5f99401046e18142f2540783aa074407882ad048e2fda9fbc4830afe15b424d810504fe01dc1d383b9052a4fa6091894e8bcb17949274ae3876a15ec405940890234f9c0078011074e0ee414a857f0aea0ebc2b6857b10222b8c15993f704a6098412e93e928030ed42bd8bf3180a2fec30286291016502a9f4c56d0afe4f9c2ba857b10220ee41d78ae305664fdc129826104ba501c24e83a7052a4fa4a00540b8bde502610f86eca80f003c00883b50af6012c6629409196d4fde1dc83af15c60acc2b685750afe15ec40893e7001e00441da940727ee10846b4825504a22f445e094098c52180c40585ef241a1bb29fbd407175209fc1d383b9052a15fc2b6849d27ee2f12a03c3a707720a549f3857f0ada00fc01e849d26ce4fa450b53fb89da0bf45764d699ad2012c01f8bb89ad32f1401e8cba95c74fec5718d6927f950162d293a6a7fb2ee49f68261046e18a46624d6995c64fec9f6825304aa08dc3148bd095c74fec5718bf304aa08f460293ff17ed2b8e2b6857f27ce00fc24e83a707720a549fd8d6926ce00fc57193fd19752b8e01f8255047a2b8c2428d2527fe337a6b4cccd04aa08f46b4540381e230e29fdc3a707720a542bf81d30ada07548be849d27f634b49fc8c0ca80309fc50b4d6999e635a49ffc629046d4fee2b6857f03aa074c8be849d27ce00f41d383b9052a4fec5d4824717ee08dc314826118094fee13f93fb27fb1214571cae30d4a2c129fdcbc5048e337c11b862904c234929fcc27f27ef121450b5367a7ee4d9c60453f784f209fc66453f5a7ea0a8414e8cf2a7eb15fc2ba856d0af6308414f8c38a7e707540e880f0a7df074c0ea93f2a7cf4f9c1d383b9052a074c0ea93ef04f609fc5f993f38442082c2ec8024a7df) (ReplayFast.packedGroup 6 0x15b42bd8c39094230b25d9c26119392eb664e824919192ea60e992209277091c1308cea90eb16ac9c490d923311e6e01580090f362eb4035893b074e0ee443a829521824fb243ac93b00561e6c5d6806d00d217fc43a8625284924ee015879b175a01ac471cbbd04922f4243ac5750af614e23cdc02b0f3601bc5d980c901ee074408c893b176920d6a058bd08f3703241dc83af177a0ac414e80f70232249207bc0f70056043c08480ff175201845f240f780562fbc07b8105183601845da4299854e029e14c80a708a2119c69d42999a3a349422d8d20814f029c69f415f8bb2176c01240a7889e3552015c02b02be08344148835014e0a642e4c45708c6347214cc0a7106a057c14c862f046e0a6c3cd810d0d3200ac1068829044e21d468e85c90c2e016404984a324a921d60ea81d302be08344718025053220943cd810d0afe15b40158829092e120408f887491c7029c41a86cb0bca057c015820d10520a6427388250f36043401e88e3090217cc3f8880509a2095460f84a3197d029e41a85e502be00ac10688290532139c412879b03a6075420d8025007a00ec47185f30fe21e8c12a8c1f188e029c64448e3807a2fa241ac5e502be15fc2b6802b041a20a424b829909ce20943cd83b903a60e9c0ea8d25090220d420d8025007a0a3c6628279142d20d661988291a4a34fc22684a317151e6e14c85e50f36139c602479b82be0a644128be5020600ac10681d303aa1e6c01e80250836300c251811f10ed1e6e12a8bf2853300ac0af820d1052074c0ea8299007a009420d883511c612043cd88ac91c7106c47188ac906b15fc2b68497114d0a66015815f106a0a64106882907720e9c14791650afe15b424b8bd9160a2fa42408bc897d3349412a8cba97b31e6c471848115f611342318d3e91c734742508d2c853309cc14c87fd807a4fba14cc20d10520a643fe8463180a09e466247fd841a238c8b287fc91c720a414c88e317932fcc12a8c0491c7043413c8481198a3334959879685330a645ff48e189420016240800491bf1b4c32248cd914e22e425688ac906b057c3148d68905f32241288c908ffb15fc2ba856d0af6300c13c919a843f194491a415f843e057c9f5857f0aea15b42bd91710ff920a60e981d5083200fc01247fd99c608f48cd421f82be1ff41d783b9105e0ac42bf821f074e057c147802b0bca15b441488cd092e20d42409419021a32cc9468c1f0c42128c049829d24a923361d783b9056220a40e981d5007e491c01285e911be1adc9fa482983a607542268835007e491c01285e911c248c49fa88cd11c609e44144835997630a466f827909460a74572482f82be20bc41a93ea9783113469248e1874e0ed422b8455272233146aa84ff0a0209e46b68c55063e0bf446748358bca17fc9b390ca905f0ee41d794128ffb2fdc11e8bf28d63182401f8436843f087c1d383b902be0a3c2f2857f0ada106424b83af27e61ac4159429984f232ea10fc3a70772057c14785e50afe15b420c8497075e0ac410f829927ea1ac693093ea853323844728481094630a210fcbf717ca128c14e88e482bf07540e9917d0afe15b424b820b005600f4012815f0bca074410f8bff089a508210fc1d503a6082c01e8025248e45f430593e719be09243248d2482bf106c60193e71a3902a6105803d0049014628884ed116500ae054802b00a250240af8f9b0bca0a643fe86b10902300c10f879a8d63347425084a31a5a30a432886cd0c461ac4156824719bd1ff602880a900560a6423e940902be3e6c2f2857f0772074c1d385750ada15ec0ea917d051e498462984a1105d1e6e6288c028057074c0ea802b22fa504214cc0a902be0a64601845902261794a048f9b0f36185430d923318191e6e0298443048e094c12e87fd17ee2fcc5fd879d1d9e489c0408be9030e2fb214cc0a900a211f4a04815f1f36179424082991a3a116441a9261048e094c12e8cdf0f3632ea41ad40902be3e6c0288481053220d40548d1d08b2044c2f283b9074e0a3c5e086cd048e097466f879b9a023b3c913879a97831794a04815f1f3617fc4be811d26ce191241ac5e50d721b0c41a8d2c853302a4028847d2812057c7cd85e50772074c1d381d522fa0a3c930829915021b0c417c25319990a660ea81d322fa15fc2ba856d0af6314c36981d503a645f422c8afd04f2335a054c05108fa50240af8f9b0bca0ee40e983a703aa2ea45e48481178a45f41478bb924c209e45ec86c30942507458440518bca50240af8f9b03a607540288ba917822ee48be8bc509ce0a62002c44d0066134492f8803000a1e84054429997921134019810d03aa07445ec86c30942186c9298797175a200c40080f10fde20bc14d829908512f06028815f28123e6c2ba857b042609449f68c4b178101460af857f03a615d42b6857b03aa014422c84651a3a45f4629c2532335014608985e52812057c7cd85ff03a607540288c0300a6091c1298bf717e645f4a07941117fe1ae4366912918a31284606421f8946501c5f2405180a2087c1d383b904260a3c50a421fa812057c7cd85750af6087c9f6940d1897489c4058538843f0144089940902be3e6c10f8029048e09746718d05244e3b3c63b942918a5087e02880290226087ca1387f68b9334b42e48c28843f0144089940902be)) (q (ReplayFast.packedGroup 6 0x8241734c518b5631422fcc0370bf13216302822299030174908483987ea20e263fc4a90d7a186c150864f0d4d31ee821871f0e4e1c9482045078c1a141a63bc04b25a531ce1e9931a98df0fbc86e90d718dd31c61fa93ba98df16ac62881db0e2605542994c5d8b5e154c2e04c59a2e60c341474c558b56213486e90d703ba314e15090e898a30fbc3b34c4b87ae0514382831a988f16ac86e90d703b60cac3b34c438b4616da61cc061056930de40a85b698670eb41d08290985b1dbc8a84c298b5e1dcc2e14c258b6e462c3b34c2183d20a9a60dc2b3056e02549ac4c1987aa4ccc18c4c05878e4cc25ffc3ad07422fb63418294891f1a2c0a943378912123c2c04335866e0e6c19a423b8476079a283c0490a0d2fa65f48261048e3aba5f4cda5049236a25decda5047a368a054c1d303aa02a229bc6070a6d2ee60f889349753117c2358d1c955f00248b6490780d203c23d6c06118351ea605c868c8f4f1a0c05f4785803247122f2c1f7130d173e23284591a39049e4938139121d02a610580430049024e08e8073920e024c49d80a9119600ac0398029920e024c05488cb00562ea449d806b00de15d42bd82611866049c0148aaf0a71049e2518d3e815309843d64093920e02a43cd8bd111965002014c651120e0ed42bd893b0c5e2ea48c3826104a634fc6198c7b198a105402980fb0c16232c0158c050032002401480932372088c110830f062209cc62a86ed024e48e414d80d50f4e1ea43d087850ff220442e785e508fa45cc6924ba984c2342a483c9070bfe4a7a483c90701522ea4465879b005601bc038806909ce2fa45de8bb9048e338a5dec24718412ee60158069075e01bc1dc82b101ee12a49fa811912b5241e5d488cb005602a41dc83af03a22ee431386290c4601d4159890697732ea4465802b001243042ff8223003202a43cd83af076a2ee41a98bbd0c8a1b4c5f64bbd87720ebc035823509ce0ada5dcc20b0bfe0ed42bd83110dda4e6432248cb8086232a5d4c0a927da18a45d488df17c12ea605493ed04a618a466b88df8bfe237a557c3b9075e48e49bc880a92d3040425281d9128524fe0248ba8905f1afc5c947fd905e1ff45e848f18c820a9a417c82f19d60904662482f849e096c65947fd977a090c5dc42999a7e114c692421f82e2071a054c82f01520ee41d781d105321ff403080650562087c04188f118e2309466d80ff03b20a7449e48f18ffa087c04180a9076a0ebc14c8065069e018441783a7080e25a447881d103b204044a08363127d23c61228c20843f0ebc3fe8061077201941588067001220bc05483a7080e2ffc047811f11964fac10f88f09197182c14582208ffb00ac01c808d005600e40af92470ffa20bc1d780a9074e101c0e985750ada07540e88aaf004a08349f5808b0c8e306c36986cd0b8645c447888ca955f20bc1d780a9074e101c2b68aaf26da22740fb88b8853320bc0e981d500c600ac01c87fd18324fac1068829004a106c1ab81d1036e0a6260cc063005600e40af92470c912abe0e88882905f2abc6468065015200ac3fe882e955f02a41228c9092d3091463740a98aea15ec4b481c1036a2abc5ec8969036a07042ba857b015217fca0f40a9955e306420d80a927d5306e08b802a983325a40da85750af607042984aaf92d207040da80670aea15ec298496987720ebc2b6857b12d2306c030806500ce018c1588c6f183231dc124823d053a31ec63584e725ee3b3c2078c81155e310c6428511095231cc2768b30983700ac608c03901191ff614587fc97832f0469f496992d2302600480390055300e8e8890e82bf074c0ea815e92d325a40aa83a7075e0ed4046806527d617fc94f864b06b21b4c206839092d3182c4b48220955f4a9c341864a92d30a2c4b4802a91d70ee41d381d5017e030c02182908bcb114c221411d83a232841538c1b186e04746a184a3185230442f28cc9074e0ed40e8845708aa35946ac9213245635e418f8c5905fa2abc47581d91052018c63f411d9822047460480451852019c6014c299836179408e8c0907720e9c148812117a930462f28cc9023a30242bf856d092a30441dc83a703aa00e414880c498371794664811d18120ee41d3829117aa045c6084bd58afe15b40ea80c3017a011424a45e59a1e17945ea845908e2350c6b286050fe917962f2811d1812010c1d383b500ce350c22b844d08aa35946948d590c0a4304953922b2446088c05c90a90635179608e8c090086082c0e981d522fa009420d8d29089a350a08ec0a1023a30dc60d85e5048e2f5260dccef00d600aa2f2c11d186e02842f240a983a60754054411d823a2f5460d84a5094635d49418d42983704745ea857f0ada028424d8c1b00ce350c6148d2900ce350c0e88ca1054e4a9c22b8d64985312042268b8a983704745ea857f0ada028424d8c1b1a5212045394c1b915220a208ec0f90192028403b8c1b0056047403991bd1a85307e03783430465306e1238cee981b0c3c2864c03a48e45b25ffc1d114ba3a945014bfb8b5607722f2c0610bc92fde00480f097e74a3c2144bef80d603c226ac4a109a92fb61238cfc97d3091c6794bc9a1be1002483c12301d923c65e484a50946351a465c8cb11e207dc4834be5913221e40fe88b4820f01cc0834bd9901614ca5e4c57f0aea) (q (ReplayFast.packedGroup 6 0x86e168821aa45b48b401e8316a84318f4a109330a84f180438485df0c89437e20090df251d50961e791c6a8431514379930aa83f1814300831ca83b4bdc18e518580ca4612a0dc3e30b4e1004868931ca8331a6406482b4a82f181c3475413841e0834159533ba1d20fbc2d5933aa45b0c5c9f98220a3df1d0491642a9855247ba0bcc17902e60092a08d40b00de0ac2196c3e90b56314419681da9a4b1cfc692540d8e2e294aa05c2b7056250263178238a2f7165c8bd4dd19bba374c1218dd0a80f0024075421b84362872a01c4dd061a1442a00c4e50b014bb69f992ed062d462e2d583ef23154fd638b9042a317437486b918aa7e70c5c307831a99af0ba466b47e78632182c3f353e7879a4cc23b5c8650ed54f8e01d814aa733166c33f8760a70305f49f747d180d20602151c3e521ae1f4415187d8a6fb01148fc51e5a3ca00248fc53598b2e125299ec5b102fa07aa999c6310e394bee319871ca5730fd488b42599bf6379c12c8e02a4ab1594285519f8af215ac28551478efa451a878d2d126f601941ac50eb84863d524f8c1131ba926c603080650561086e10d93e682db05b49cf430987660c24148423586fa0e044ed423185b24cf210dc231046a26c41f9826920aa19d4343865b26d21dbc1c1873d012643c418282ed043646848cf91ac843708c411a89b107e609a482a865b01261cf467993690ede0e0c1c480f305661fac10d806b26f6500c03c82dd13e1415639e83d519c60a442b683110ec1271e1f290ea936326c44e3430587aa0c149f149b1936230b411849b1846a08c41d6840313621a044e34d2188764244022828e93630f5492a875a846b446411a44098bc2179c356421b84d218a46a583d52342139c10d8290846b0f5497d823508124354690440984620f543b7840907e20b1c58c4235864626c4118823526fa18a44e3876f0d021b52820c62526661c724e3c2c705ba2cf2118c2d90462271c1f983fb158e0fdc5b1871720823242687c25d04c2091c7fa4bb38e2e41524e3d3e704620fc41fa8bb307120b1c58c8aa510ea271a5d9c23107e22ecc1fa8d0e976708c41f88a5304620fd44d8c10326b24ae2118c2d904622982354ce3b04aa37e2118d40727e60e0c1c49381273209a407986a90c5e08c431487eb27ea03244d88079176a500a4d8d40113611aa61ea939927e610341c19381041a09a411c8d4b003201943ba86a90da22ecc5da5407a7324e049f981d107060e2413480f3230e08c431493f5280601e44cd5403976e37748788255060a37429fac3d526f64fd28c3d1871a5a078aa00c3ef17f61eec432938914a54e061ea840d27024e6413482b122620f5407987750d9e1b4496f8291239a082c00c8bad0d514ace1f792b2a7fb38241248e3aa7eb4fa40435381a7e60e249cc8269056203940e8913107aa10343ba826901e61b3c96f8ce326f64e029f9d11927314fbe174834ea7cf0b6453053e3850a0efa3d3c7a7051d4f7e0f3806903d14e661638a30a703044c5db537b8072021a3dac7b50e893aee5e1825f17a5343e5cd93c1058e2c641b587171a1e3aea9bcc70906314d9e0318180a6b31c5c648533d858e2c7a99cc6250e39039e00580e6a5734ae45524d2196322ddc6908abca667175c322531b8d4a2e8a95cc2292571458e0309162a62709647a14d2187d63482959c269056244c4064869925662fea97dc3f5080d4b5e15b82b10c5e356603282388d53331435486ab1ab232ea969c233278201bc0f152b986d63d526acc73f1ab1348634e8d21256743648744cc58cfa331294bc15b06654a3e2d59198a51b0f741b28400a50705ec0f25261878e1d2292fd1e3196149561888290a4a71c4c62842a385461d92921c16b038d48e61c2821ea46b1a0c14952338efa3dba0a9c67f02a548c63418290a453169c99c522180c201a40e252118372079a677c3e119dd471692d8534a37b1de436e518b98a24bec0ed5169842235928b2d0e922d22fea8a8c74104da0efa690c5ab1a41336e6238cda8f5f059c3d7439d839a4b5c0e342a3873a0a8c19850f787d60772865c1d305d643c26bcc0e51af1410e3798545262541060668b829fab08a45184f9b8432473a682c1e9012a3412752c709063536169ee81e69aff0ecc1d283b91a8535e607180249aeb04ec0124d6d85da1bb23f3c3190636011c11047b38f661f9a6b4c58f14ed359617580249ab30f54878911105da17ba61cc0651871352e1598d2d056d351e2b6857f17aa126a6a1d11125720efa69fc3e107ba2af269dc043218134a61ef8d289a6701ac4054d2d80d608e2694c3dd1631349617683be9a43032c0ee4297852e0c7a68ec3bf222209b42f74ce387aa338a687cd0f166603345524d1384360a4a687c0cb019e2b52685cbc9233134160f381e91a0301a40754cfd808a10ea67cc065046533ce13483d5012643dc1474cef819a16a40ee4ceb84320a4a673ccaf21e9338e1488cdf860a0efa66dc7930801335e1fc83be99a705540e3465984da1962666c577092933263309380852f0ecc14b4cc587aa086c65fc269052132ee35486ab0bdd32de226925e99670f1c9f143998b2a0e625e0c3ed26f52ee60f68bb88b9317245e04ca183fe4f7a5d4cba9281532462d5933c80af116402b4031806235fa3e4c4170f91136e20b84da85cf) (ReplayFast.packedGroup 6 0x16cc37cc77d091d13c69a586f909e1544603593feaa1f0fbc0ef550d87da3092724c1151c9135a62c48d68a4530fb49144c5d8b223172894c3b90126196c1d382949837504c60d47df87d21f7a5dbc44d22512076209881c850746b45d6828304c62edc1308c9eaa17220c0f8887a98ab0f7c62a518d8b4646342db55099c2e118c716550786323c3418b5505879a1d22a81c25f04ba09446f854c7a98e2262a80c53d14092e4609d8b90a9d7180ca7554ff91661bcc46153598a024d62a7ec60d087543de06590f69b2b044c0868d94a9f7004c00480bca9f318d42f74cfd892633f2a7bc34d0a5d539e08181131b41369e08181131b4d0a5e14b8434a9b7539470b94e71c593806a6d8e2d04923802a7ac3d70ec153ce2d19394a9e304b40a554e9841653a27cdc3d505223e6c14a54ef8b1229c25dcc4c709c3132c53344df8b662ee209fc4e1027d0bb617684de99af074466b54ed8d0250aa75dcebb04ba098468654eb808a10e2a72d4e520c6114c84154e9841e0a42a73c4511c45539622f846b20ad2cae2c385851655538e3058694a9c3408424c4b9189ca2e42a6fd3c125761e02a6ed17308661e1c306831c93bf15244ef54db848e098480854d98c0610e2a6bc5870b0a29d214bc04b052d2ee62e38bb90b66171c4904bb99772243a184c3d5061153561eb93d70ec130962d18c249b2f04546cb54d39a4a1c22687cd0f29a6092412f8dfaa9a7343c70182451c2153462cd84949bdf5344700823d1bdd534612982471f51533ea5e93f0a99b0fac66f54cb816e009209fc2eb027d2e461758b90a49f174c92754c993720af44df46ff8b12161c53d44df8dfe137a875d0eb1e8913f60a28147010d13e627e84f89a3b0f5468e54c783ee2202a62c5890b0a2a226bac0411ae9530e52d81f714014cd61ea93348bcb1794a6189fd0bcb07f42f254c383e22642a60c609086533f63048cfca97f0eac1d0831e956f0df455b4a9595222a52a5ec3c5078e288295bc1bb036a4ada8aec06725d5337e2d2915d03b50c2e01e894c84c70c2c66f4259838a0c3c0e5425784ae098ca5e824304b60962131c25704c6093412c54bd9bd2093c7d24257a97a52fc11f825704b152fe7fa82411c2152f67dd8fab049637c2650c5b319421044495429787aa011402482969b2f04340898d96a9770ecc1d2831ea97301a403593ee929719ec49581f7124125264a4894a9acb44446b283bea96f019c0904ae185420a747ad494b92962b84168895692930b644a454b58bbe174c3845379841608449bc53a78a9214f44d74aa18c821cea4a0c94105b22a824a0c93d058a2502550c2c715414de62f685db26f12a5655082bd152943f660283c721f92ade1b58ab695230b141678a909d4b16941f093a68dc70c6c37193f31d49252616282cf129152ce31c86d692970b1c15e894aa2cb435c86e826907ee4592a58c0150012054286fc1ef21bd4d8e1ae9362a95f31dc9d48711093152b638984d90a711bee2cc86fb0eb9529e26e8c6ea93b44743a5549b85ca526aa4bc2151f7d1ee61f387b89b37183c3854ba59b362e945af4d9b8dea5272073c06101ce02221a4c349294d276e4ed94971691042e08581111b35501e0059406a957002c00480e8a953088c00a85d705e53bae01e80869dcb3bac77a82431dc9529e09786e98dd20bca2afc55f26bd529653081f3140d271e4e39327a64e1ce2a51c16f00c2072aa50c35d07da4d8a6c2c5b11b09527e2d89214a89f0fdca27549d8de62d6aa4ccf53261a4ea43ad52978cc64a5aa4bc3fd292d0c061e183008abf0f2c151d0d70546157c98e525da4ba1b8ca2346e78c621b9a3b1d3270ec54a3e38c8538a3b7526494747b98f721f548ed54998f721f54a4c549b84ce0f243c454998e2e476a94bc6f50e8d476e172835f252d1d361e5874ca26f44dc32891da891f0f64247549793b60dfc4e7549587b20efaa49c60d0e1d5246305868ca91f155c996548d86be0cca5d2c6f717491bae37584e505e5522e340943f0eb552268689388a1bf0fbc86f548785ca0bfa887c3e3221d52161fd85e30bd21ab4a0954838bc617a435654818036003405f547f803602faa3ed0dd21ae45923e1c6f90b1a04e43e1547b8eea4da2a3cc3c328d90a8e17282a2a8ef04e45424cc98796332298dd31b167a51d634d8b32a6371a7498d5473807202faa38c3f528df0f4420642a38e2e0a8aa36c3e328c14e1e38b938693b70dcc1bc89daa70f0fa41b082e5039e16ac6288c910fbe218406482650faa4e1c158546b8c4e17baa34c3a306a54cf61fc933ca8cf1b8c9e7871ca8cb0fd4616546381920ac2a30c3730801517e29d850ea8bb0e94203545b808247e2a2cc22d0561515e17783bea8ab09a488694538522010c6425451807a088aa27d0dd21ae462c1d99164a89b1f3417f544b87ba10028b2c3ef22c95126172885f10c21f343ea879106020ccc0c58736a88f174c3855445a66e4e22a21d1cf051d00be025802ea8831804385543f852a0a44a1ec04325c550ee00e800f017d50e69cc877ca1d743ac7b34e5f8086010418b40c38186397aa1bca8b097a29faa1ac3fb277550ce1f98c2ca8630f8c891542f8012052a3f3c3d70fce1d82a16c5ab07de076aa15c3d70e0a16643b04c4787de311a5fdc3ef17f550a6217814722ad))))) (q (q (q (ReplayFast.packedGroup 6 0x1cf42f787851216242432e8d390da234bc30d86a705360a7c9ff8ce08883340c69383271856128c2208c7f0ff1110602c844098ff1d044198c7f1a5e188c35686d11a71340e12f82610492340c5e38ce100ca202c69a4e9f80b2128c74f4d359a6234d2242c0330909316e3698c1697d711fc2408c5b11962faaa99c26117ad54c6a1e8cb0a5db4bb469353f98e7e18cc9fc52ed8bf21fb48d795310c664bb2a98c73f0e3a0d14976c62119d90cae307832aa33f1cf43ba4e85808e3a12682cd730e3e3642195c73f0e7a44b41954bed848e33fa195d19f0e110c9e1938bed22e60cac63ec459089a2f1a195c32717da45cc1958c319796119468f4bed98620c9c19583bb075215cc1d88c7918ee54b431486230c962fb49a682b31a0a03b49768c7d19c94bb61dd83b1056611645ed8bbf175e0a7caa04c7d848e2f2a63cc57d0ad6125c465849497db15f42b58bed18ee125a5f6c3bb07522fb2618cc31064e0cacaa68bd298630cac19391b488bf117c5e58451178d30362e384df126917462088ca112690c9e195803d064e321401785d12a6a35022e8c327005e00f4642832b2a6a31f2193c32700c20cac031806500321d041dd873f07620edc10582b10ba254d46068c2f19ca31e46a0829d0c0a4a7c2f783591a9e188c19795311a913036193832b0ba254d403180190e821cfc2b9857904164bb463e45d1864e0194210832b18ee54b48b99533011e1744606902100c2550c6184c0d88aa33a40e08c0c9863023c22a854f1861550e2e8832b064e31dca9691732a660ec41dd806100ca0ac414e95418946040c4ad45d186560c9c63b952d22e654cc04783b10776018403282b1185e33942e8829d1a82040c4ad8623094a3522a99c3b10776018403282b100c60ea49a686b32a8230bc6728d49094a54caaa0c4571a4554ce361829d1669348e1d883bb05621acc6918c2319ea128c36182a11669348e3598d2318761b0c14f84a11669348e35985730af2537c6918d6aa9bf0a7425486c316694bb630285ef1a47189429c45d1864e0cac0328ce5049a341c0e085d0981b0ea41db8ce919c206f4909831a8ba30cac2b585792a665504810840f18190c9e01e832b011a0c9c20c85d90bc2088c1d483b71a4654d42e8920d1a7b350463ec44d1a4d0c9e01e808d07520edc1938d3d2aba00ba193c03d011631f400d808d06560ea41db820b1a4649ac0e08327240e4bb410e4327807a0234195857d0776022c63e8d230382483c1d483b1013e036c203953f29be4fbcaa1844d19ca341c64d832718f1550e1d483b1080e325c6708d0318ea0c9e1ff8327149131f601e83b70af2082c0128c7d1a7b00f4045832b07760ea46918c7722e64d343258d3d08da11546a04d3d9a7a115c6ab4d239a4611842268d3c9a47347c22a8d22aa7f0eec1d4821d0446182c14a4c7da41e49ac09a432b8656556463e955b007a019c046955f2a860704290953eaabf0cacaac8c7d2ab600f4033808d07520edc1058611005e53e4aae846d049233a2aaed2130ba1556e8ae946b07760ea41d8820b1a4e31dc308952d22e653e4316934d19da35ac159829f0d8628caaacc32b28d611c46939557a8d6082c30894f925bb091c6764d318e4e1c7c6818d9b1a6136266c4871f1b0d31f6105832b178e18442b9841b0ad61d042be83bd0dce2f7ca358bd3204211b45e784ff16271c7c5ee432b88c60caa3e0c249177d174693581c1063508ae10286df065e17443e0822a865751ac2328bd300ce4b74a35846517a6019c01e808d08361d042be873f077a15cc1d8856b076e082ca7c86e70bde35c431684611aae483c0e08c7d06a634341958b12a8d7082c302946aaaab48641ac54f98e821cfc20d94f8aaa718bc3a084a30d6e0ab45d753338e7e4ccaaa8cd4d0e3e353a6cdc73f0e7a0c446cd554f8c5a3502aa6c4591a813eb62d58faca8d71d0439f841b28d5552e3a0857d077a15cc2b58d351a3e106c37355499842325a242c4850851117e22f846b1a3d551e69c845317c555161d483b10e7a101c3bb53398e7e4ce2aa1c46d08c6348aaa0cd0908b6341a281c5030e1154fe69a87271a0554f64a594a5126954ee2f2899b2a73281c0f78a60aa6f3464a95553588ae118c68f552baa563422a99d53308a2116c69155339a7a119c68f4b1399da0eec1d882b31ad60a7c5895531894a2c5a589cd0d07520ec42038c9f07fe2c4aa97c5bf23c554b63a0873f0416106430885ee9a331cc43928d18aa571c9c6af55299a82349c2298bd297e711fc2fb8bf309ad54761e9951c9ccb09ec732497980ca4baa4bbc979130a19a44bb49798cca198c4bc552780ba111a000c44d08fe17dc221800108514a562cb92950a213d0e6e8825b049e3d0a3b5c5ab07da465c35287bb0ed51c8e1f185890e45512e34186d8a87b079c15345fb86ce512a10bc5af07ea079a01ac0350bf6085a92cc3112879470e031803b24b1188631091c2aa4b16b49b255238b2e1422a17c015285d548605c82929b0b0fd46c2551f82b60f9c66f551d8ee21d72871c5910a9a438a9dec38927791c8e1e38c43184a205c40f90e10f2649843918400a6bb0ba41c2935caa372104930551987a24b02a8bc3d30ede054aa8ac937097224c24ddc931096624b2339c67313751c0634287010ec151861e19460aa27) (ReplayFast.packedGroup 6 0x1f02002c0010416001c152841b18f21cfc105832b05761cac3928d7b1b1a10fc002863127350aee20d87410afa0ef42b9856b0416356c6ae860b0e3e1b9c6af42a5807a31e4193857307620edc290830b054a483ca1e925b090231a45b28c8f065e32b2152c03d064e15cc1d8920f287a328c4658bf0820f013420d8c79064e1d041dd873f0762082c6b38d271196182c60394f90bde1204676862d1ad60acc14f8b22809b0c9c0268107054a35ac2b983b125de308464f42a5864e15cc1d882a51a5e4bbcaa442a5807a0ec41db82a524b60aec185c0670a42023490781c106a50aee10582a529f2183c23f82bb1b0e209410594f90c1e30f46ae8c790ae60ec42b585bf195207a42da8ad104be076468b9145190d0aee152806705761cac12f8d08857715cc2bc914517b10a9623f841b18f20c9c3a0873f04160a9431685ef0c1e092467b82bb0e5633a215dccf700ce15ac2bc926b189a14445c642a5849233d2083c04d08361d0439f820b17a62f6c31685ef0c1e2f74080c71f0e562f7c2908bce809b04045e3847f17a61aec34c865b18f20eec1d8804d0dae2cbc08382b31d7601b44058d9b16262f7a080c6bb0d32196c63c8327007a040436b82a50575041e34c83bb07620adc0838b2f0542111215dc6bb0d320eec1d882bb0fee0adc083824919c10aee32d83bb07520a54600848304fe2c1a152c47f171d040635d865b1a4e11fc34c8c79064e1b5c5c740f98c2a188c31286291a92353c672864f0dbe08143c140a1807a1a6419383bb0ae60ec44bc894d0116339461782bb00c60a94592895903d60334551404d85360a7c0838bbe806749f42079550800f34ac3058d312a9500163a0873d29c500060268c79064e1d0439f820b000a001c30286230bde004486080330d5a00441dd83a90d721b4414a80a108fe0004620882517da1fdc5f140a18da2360a019c7410e7a1b343464007809a00cc23f8481000e359c4658c06800f0014026803308fe1204050800711961b3c60b4007809a00cc23f953304be09246888cf124fa103c003871f1af5028663c843f1ace040406a403398f20c9c019843f0142172c6b340a198f200cc21f8005064e0eec1d480d50202028414a80f9007a449411040f9885654ca06ac74107760ec435686b30c5e0ac2019c005064e1ae401980d511961b3c60380f902022f9a06ac0330d7200140268327090a359c6038001186a2094676824717a6045c18540018bee0164251810309a22edc4018801000620ac3f791af0f4a000406a85cd057a19aa242c00500661ae41938101090a128c74f87f9100a040c2684485888a098412f8baf184e49f42078c3f0e3e30f2080c8250202010c1248261177e01846c0410184922fe207cc4a31d3e1fe440284d1020232c202ec62f0d6d00ce02e804d0d7203e401980a1000a0c9c08686dd090a09842f9825f04921fc43d1880509a2135c2d991e30c4220943179553184e356401e83832a7d18869338cf0890b359c61a85f7090a20943f68ced0c2f46bc310405d800a1b3c63c860b000a017467f824719fe09245e9832704920914686840f1d0a35bc6828c5725da35c207cc059094603e465b4445986a0924611405d8e7e20949fd88fd09463102002c04d18f21d0439e805d0cba1ae42228d771196182c34a8c0f04e6043400284a31876185c5ed879d1ad6097c1248d1519ea103c93e8d888f3b1b4c6c54617887a15cc2bc826104ba091c6b58d1519ea489c6998538888b017402683270bee11fc4198bdb00a600b421487ed0fe646bc3ce84450226097412380811a2a33d4767922718be061c641444597b635ac30b84449067013423f865b0cba017463c86d7064e0eec1d492f71716128c61d8295105f00f43fbc117239d197602e804d18f20c9c21f8d7708fe172e3648b8e88571b145c7405d98f2013402e84a108560c9c41b843f105e359a27ec11726f510fe3a0873d292110ae63c804d00ba128419387410e7e1cf410586b90856182c34a843f11f24e6a21fc04d0942232c63c87410e7a182c34a8273087e13f4240825f04c209245fe8bab17f2103c3198c130e3e305227ec4a118f20c9c5c5443f980e0434002442b98f2013436b805d8942186c193874107761cfc1d8820b0c0a19742f7878511fa11fc24087fb0d720174472823705360adc21f847f0022088c193873f0e7a1fdc3fc87ef10661a9c2e584fd1af644b4384842b17d513f623f848118161cf448583270bf21bcc5f59237120a2f5c08b84fc91cb0eec1d88cf105660a7c47247fb8d86242232ec60509421d0439e86290cba1a3441b83bb07620acc3fd483788fe1aec5ce47fb99e21b0c14f8b348cbb18a419383bb07622e2c23f848100ba33c41598441853e2c9202ec8cb18b5013663c87410e7a340c6938605009a34ac34686d31a7101366818d270e82013435c86bb239234ba026cc2b1a5e12846158d2f0c3611046818d2718f20c9c5c5865d090620dc60087fb012a017c2218ce1009a014c02e86291a5a2f1c63a81171dd605a40744c2b8882196c6818d270c0a1d041dd873f0752082c31185ef0022088414a8d031a4e1814105873f0e82188c2f78011044608844128ce118f20eec1238bc7022e3e6a32ecd031a4e181463c832704162e2c32e86150c4618a46978ce10c9e48ea32ec7410e7e)) (q (ReplayFast.packedGroup 6 0x1b9e20d841908aa11b482c46918b5e160233cd50b117119762f085d90836197433c8649210519e620d865d0832118c82b465d8bc2176432484190cb919ae13c8e7e8cbb115c22690628c9b187ca934621a9ca1174239846920b11856227845b1c3117de27682fd11d917ce2338e248b9b0fec0f445cb8b2619e202fc8a10836172c2e6805f089a32622e6c41b1936114426b8c9e80bf131420e841f00be16e42dd858080bf106c26b805e8b97106c20c8c971efa3dc464a845508863dca26bc5e10bb21922268c41b083213447b884571ee9134622684631f01131620d84191efa11347c34207840e08243c44485a1ae48a2222c3fb03cd110e2dd85b921f511061e7840c887f0f8c200442b89063dda214c6f311fd0ef60f8899c867f0cfc93c432f8ba61774348432b80ca49a2193c4dd24aa4d92185c5af0b810aee382935c854b1b5c1498b0080bf017c7c484571efd03e60da81c101f10a0e28593830a19092e125828322563d9a141c25f0c99092e7c4825f1ec9040626284b9171503e693e92190a6902ce8b980b918ed028625f84c909662e72043c4bf2985017e23684551f01015e2c885be809b024420383d30ee9001e31e8641173100162ca951c800300040178c7700960ea41db8007009a0014909850122e60c6c0e0808d011e018405c811e800b0014000952d00ae017c319803280bf001402b8d19000a54ac02bc04d000e0004308856b0af2103c059404d8002184442780068067092412f8cdc800b001c0198005000254b40178c7700960c9c1d883b722e6408402680571a8a350468386830c4618943148d491a9e0d4467286c306522daa02bc3bb0752015c0a291c3011a023c0308065269a348a02bc3a90ae60edc2bc831b2426092c6868d57048a33b431987291ae10136000902122e6001c019861118ee012c1dd83a9076215e42078e8524de0704046808f00c201949a682b101aa192c6768d41186a537c6b5403380021084aad4007800200cc003804d2aae0004a968d410c5203e2029c343278101361308007800200bc003831100662f2c5ee946b02022f4a003c03300021844105804d179651ac003404d80660004026955704ba341a026c6391d7500ce000952d006618a475d80010c223a14026874108321cfc01991b92a5a18a402980051ace35ac62b8c9f1196066402b8c0680a70984026c7410002106439f8611006646e4a968629000a31dc5eb8bd317b6232c36584a117560434026868322e50136091897c80670c9c000952d00660134029862325b9014e0898053000254b430a8327048e33d425084430ff2201479e8796809b0eec1d88bbf17a6188c1598bdb09421102019c2610f81001e0038bd2800b001402f803317a61f0402f800500662f4c0008c770cb60eec1d482952a5a18cc5ef8ebb24b22c4a019c0012a5a00cc3158c770cb60eec1d482950576017c0258327010e0a941d8857318420284968804c814315cc2bc85388067000463b865b07760ea414a805f00661b5c050808705062a02043c001005e012c20c83b70af2082c04340a1800231dc32d83bb07520a5415d80a11a910aee0008c7722ba0a9605c91728143196c0008c7707760ea40508294810f018408b8095239a021c8be87af1aea04d2050c00118ee45cc05c915d0141017e0008c770cb60eec1d48295000a54b430a804b064e15cca3586230c4a18a4364805f254e408405c808b011e018c90b42838946128461d405f97962f6c5df864f09420a7c91e805e820f15cc2b5952e81f3091c67240778ae615e42974005800a01dc32d80012a5a041caab80f90ae615e4125c6250a5d041e00280770cb618e407cc0010c2215f42b5857922e6408424d8ebb24b23a1493740b39d0a1432026cc93195a1c9c64f40338d8a1aec6b5400580ee196c000952d005e31dc0258419064e15f41d48573076215ac1db8579041645cc24d80b9016640849ac84ff0636041c00286230c5e00cc6108282800b00048b98c770afa15ac32d849b016640841d484ff005e0edc9ac831b21c6153c05c853b00ee54b419383bb0ae60ec400287130c4a4fe429286d7056650f40264005800254b419383bb0ae60ec400282b301f2308465294e7183a0a844ac4107800254b401784490a4604fc8be40f981f2112407540f98ae634049ed4005800254b402584190ae6082c31a800500d64f6c9ee80e8809b1cf408986c9130a26044b085892a1900ce315853927ba01a48e64005800254b430884190e820eec39f8573076215e48dc8633056e14e4037917d02ee08ca000c00124320014000946b04c24b72000c001006635041308004806700140008d1f005a31e4193820b0c0a01346a285f708fe10a43f8882d006609cc07c8d49054a1ae48d040f98d764922019c0011a3e01346a2847f000a00b419385f708521fb430284130e821cfc10592f9218200442f7862901f233946a6824b0622341a002cc7900020c9c1dd83a904160014302946b1a3e2f2c97b8033009a351414a847f054a35245c5882f020d0a963a0873f0c4617bc48086d11aa50136000946b18f210fc3698d5280670004002946b18f21ae4364843f1a8900160008005179600046a080330099041e2528c2e806700046a0803304be341a019c001006501361248ce4800b082c0268107000a2f5c3058007a9f2) (ReplayFast.packedGroup 6 0x21ae90c8cfe906b346c000825119b120ae1d883b706a214941a7450380021cfc1d4873d076e18042819440904f000466c882704a2346a413c00119b2094c11e8be3065633fa405c73d0d2e32a45b48b4d169d201600883f704d20ba487a90cb03aa44a472f802529725162401c3b3074a0c5a2e7c5cf14391fce00880b129951a463488f151baa061c76c46919daa36d40c28dc28cbb383422b8e108203004430593fa81530044054802a814302840808b8e8c8711f425f84ad02022e4a2f5c5eb090611fc73a45eb9cfe120483245e1a98629da2ecc5d91bba091c7ac45d984c209246e945cf93ea07dc50944d793ea07c44c444d5872e1002268d22921b2465a262c38525b5004645988b90cba1544008444381c24f22011c2e923150046011889d05b20044435441b81c20fec8ac44098786102220cd0dd21ae433c405939488130dc42004225894a463202fc3fb2629014675282a12319007e2d888cc803311942268dd8802322842f085d90022190c26880191172008c34880110bb2006445c805f0bd6007c38485ad00a1017e011877680a301442c988ad096a017a00fc019117200440118777003e16bc401405f8956240200fc8270b2220ac87d4019802216cc45087f300461df426240119142004445c87f309ae1342008c65d0022228441a80190b9e110a00cc41b0832229a008c8350d72004400f8871003220149a980c4803310242d980f3004617842ec841b003217ac02f8803263216bc2e185910e124f4c11291611c8a431484a902508b21352438c123106b0064008808c8d231a44401482780460744401805e8ff7094c5ed47f3804621ec44e45e787e2179a3c7c5a317811a561f991308d1b14f49ea45e787061e022e5c6f32a091726413825104aa08f47fa445f838242f2011c023116622e2214c78f0e95107e2a485b6850300046618cbd09d23342011c4090bce176420d865d00461dcc3b885bb0b720a0434785cb0fe6047487d8d451aee12843fd428185020f4432e80230b7216ec3b9841f0cb6024c87d95450cba006400889050bc2176420d84190c86117c450441f91fe172c475841d21f50a061e8865d004616e42dd87710ee6179c2ec88ff01721a3420e844303a20ebc1408406883b0eec41a42818046100c3b987710bce176432e85bb0b7223fc05c868d0812106c20c8281112e44c4221940f0b922282140c65d0032004400f80f104060482011c65d0bc2106c01180190bd6107c00f93a10aca0a0420e83d126d251c420680f101220fc4090871d0382060429c441da74216542c885d90bd61c24204841b0b26179c0088419003e1a5406286d90fe6424c74390bf20f6430c25084810852242a140d3a10b26007c00880bf0b2a16442ec85eb0e121594438841d050121c62f080190bd6007c1e89369081a03ac1f88e490e3a21dc438871712050a0620485e70bb21a5436c87f30502430a484c45708e23852482c1c10111240e204841b218e128484b48fd894a3e0a2e7c41b0832173c9fb8bc4914f31f4618441d8aa21972028c0510839102645988b9114e164c20485cb0d9e4e82476c253047a095470148a791da240c45388fc920722cc45c85e70bc24c6435b48ff803200ac87d83a90776000414748fd9166017c45c48a7854e22b425588a691f33e941238de891db21ac45384b111592396070933c91b712fc15345038a060c5a33cc3cf0cf1235e7f482491f692356064933a919b03842e648c3a93a43a2459c8ad09662282441c48108fe39623f9c7f3121a236c33289029007200c441429997520a6241ac00105210a6614c883488bf117ca94489780020eec1d482909127464c200487b83fa21ea446d32d102d22267f7823d20492116422873a84fb000413e475b87b21a043ad48058b36201241bc5990ede1a049e248338d0232fa417c3f50eea1032416c76f10111d5e87793f08cf30e0c95f45f786ee525a229cfb1048e37d2140c051044a16442cb88cc844b014422982810bee008c008814b116621ec3ab8679117207f444e83f529fe0894206475788323c042f385d90b2a164c34a8f0f08fe1bcc48145f78502179c2ec8419116621ec44484ed033604e481988930bee22740fe88b90b2a164c4618695114e19a483d45f78bc2006420c83cf264a0e0c4468239112e08a4803428190f60a0433c88b928e207f444e42818b2a53fa112c59b0bb2004400f822507b21d5c1eb8889018a224c09c8ee91e1e0a04726445388323df40118011029622cc2768ee2837f0fb48c64051837e43ec2298051195e07442e1867888a7106469b841f0a12358427488b280a310640df90fb1a6e106c6a881d100a206f45f08caf08a60a9a028c4191a6e107c0288c62837f0edc1d480010cba20ac0df882d0002336420c8d39083e319428885f6905b106c6a983b1083206f40d995472a6106fe18f81bf063120ae450841b1aa6106400c8011011a551a20ec41d083e363c6c88580901705543898534900b107420c89e2900722740f7887a8d23165439e841d083e1a423fcc4a109463ac2084c1091b3d1fde2d6852e8d23074434847f38fe6240433488d68fe7198433188d48f83095411e90108f4b16b4298479d87ce476a32ec65d11411e5e1fa92e88f071cf43bb4727875a0a3a373c3f318c11976393865d09ae1b9a393c4610cb9))) (q (q (ReplayFast.packedGroup 6 0x493c03b86cb0549016e289805301820bdc32786392432016c01f806507620edc0468065036e144202ec74100b9193e06092192369144e28986138c260302289c78500a60bdc0608001075215cc1d883b700ca193c20391e30cca144c18b808f0aa606dca1e880a8ccb000498c82a704aa322a327d21907620ea420391e30c72016c01f80650aa20232278c58d09e1187601f84348a234aec1a982328a0700046454415890a213217bc2f70182014c20a873f0ae615e440d9536882b486417b42f9a23a314217bc5f1018108ae9878530840b15cc2bc93330a61041e34b91f50a15035606a810715d6198457841078cd2198c5aa40d596ae2bcc3328b608183014c060800101aa2f0c1288bba81ab0004129825d1971030606a80530f0a00041d483b1076e101c06083190a06041a060c78500a6035411583b10752101c00083bb01820bdc3c186d30522483c01c8077141d03063c2805307620ea4203810707621cf439f87852882014c1d484070ef20be40608603007e438c21c40c18f0a0ec402983a9080e1e0c93680c10c4a18a410240c18f0a014c11583b10752101c3c186d30ad615f424a86d124da0be439e873f288215e4288800107760a449018779076e10541a7835300ca4ffc38982b70aa2030403b89b715e62bb4574861b86fe410a20ad3391ab2081217dc36521bd0be61d883a9080e1e0c91580f910564ce4936820587761b44369800107520a4435c88350c360812115c73f0e7a0bd4a20822b00760bdc0de91d724d608aa17bc3b10752101c083422b800208ac65c8cd105f63122115c2f705f20bf462740f980ca49aa06ac0530002331c1288d0c80b754d469e405380a6035401f841501f2016c02980d5011208aa20ac05b00a603541158065011309540444281918e0af4462422b807e00042be85730ad615e46638281233608ac2368cc30a42484c66a871f19a108ae0008573076208aa140c0010ae60ec422b822b9afa50f464540d580b60354073c0e704aa03560008cc704c22eea03bc00101aa01dc66540d584f609e4605405380b600041408cc700a60354073c25317a503561dd83a900020a3c6638415011308f4676405380b60a046938001198e08ac3c2857d0ae60ec42b5873d00a6113423284611a822f4c6ab81c10112035430e852303ce039c08b8c07092e09e42408a168c3b35ac61a84a5054228b206ac6cf226d02261dd83b101120adc9f086cf01aa1872044c3bb07624bbc15986351025014e02d80010502331c11587850ae60ec411e825319da2f4c04481c1193e023c1538c21287a233402940898002331c1298bd3047a33b41958c5700ca083469383bb076215ac2bc8d570a1613ac57f82d304f20af43278c07164e1b3c04482b68c9f355c3a0856b0e7a15e4347941727ca35bc2748b948c3b00041dd857d075215ac39e864e850308ac140861d0c25193e24b942281ab193c06a8089802200e41db8579022e025495b80888c9f018406a461d88c600041dd857d075215cc1d8856b0e7a09541248cb524fa33543928cc30c3a322c24b828f054e50f49278343230d187601c80010ae60ec46458c2125ce50f2309c261000209545dd45f18002092412a8cb4882b004401c83b70af208341958065253235f409a92068503000412a8cbc8457016c000822b197a0954693422b8ad615f424a805b000208ac14086130022105436380010e821cfc23f8463171e095447b86d719a217bc315871f19a91056008800107760ea414887410e7e331c13d847f0d922bec58388d3089a1b5caa785ee8503016c115856b0afa125414086ef00020eec1d4829100b60d6c2b983b1198e09ec23f86c915f62c1c22684610dae1cec6a0869925de20f40f490d721d22a5a140c56b0afa125400083bb07520a44231800104aa11fc57d827f17ea09841248bbb196a019401c80f981f20232115c001199609546b3407784fe2fd202dc05b243221aa02dc7850e820eec1d8807700b6189c97786d12349016e313805b241a490493683bb07620acc20a822b050211842328bce850321c42bc856b0a12000465a8281053e2c9a115c0010ff6333a02dc5210a46189c00083bb0752490446f920d0c920a442f8861b199e32d46658cd518da32f4668829f0c3a193c02d84130455186e2b5857d092a0edc1d88359047a33ec6788ce104f611fc38b8af4882b33841238bc680ef1e1400083bb0752209c41a80770c961ae436886d3052221dc10283b1076e08f467d8cf519e2128413d8afd089a1c5c6708af724ee0d62102c00107760ea414883b10566105439e8ccf196a332c66a861b0942081414f864f15ca2cdc35387150cce208a43bc00110e232d41238bba90e308f41298bbe80ef209c03b483599ca000411e8cc0904f00044138cc1047a3392413d339068e1894413923f106a08f42268ce0906b00042268cbc904f00042b983b1287a322c11e8c8e8f0b209c6b988350f0a000466c823d19fe21ae2b98579244e4fe429c48278002095466c4785800233643c28d73048621aa3c2c82718ca1e146c9800119b20ea41d8856b076e15e4313920d1b220c7c17e923f1a72144427687211ac6148c38b955516851e162b983b10a5a54c44388d730a42358c31892850e821cfc033878517c6180c2348d3890e318c4438844b17c521c6000825b19b1) (ReplayFast.packedGroup 6 0xf4c206933f07e217b42f1871d0bd21abc5a6932f112902f605e886896c31a04a7440bd817a22d425d88a896af0f644194b5587e625da5a7ce8f053e3a5a4c0c3f706b12566479869d11b902fe2a89242817b02fc3b680bd0b2a03cc00b801d0b8616bc4c040bf917612f445440bd81e6003c00e80bd12b202fa0dcc1b907212d36445869d117503be45d888b110203bc4544b43a9d2237c04448af871222ba597d3710fc52c9e1fc9380964b05f4a4f407380e653a2467d483056522fe2d781e6915f08441058b2491132c9c90483e3117e222443c837f078e22bc467904303de1c5c44093d311292c9e45f888910f20ff45f2884711692c4e3f190dd21ae2bea450c23d04aa406a444c889112a2c4c38b88a0962722242f185ed0e3922864508889112a0d9c45f83dd07fa08441058fc1164e2c4c2a784dd028a0c5c1ea8887165e4814a63827b19652cbe2f18017116a45b440d4b13917e176c2f688af0e122c4a593c5db0bda1c2c448897d20a522b62a9859123a5228645f83c7111222541ee8367114205540b58881115a22d490488af15eb4e3c60248ad87fa531c2d288ac914322fc44488a1116a2c9c44a8b2f0de622bc0a2854f0bc62bd422581c4965f0f1c1fe8b0110b20b1416c8793111621a42fd887f298d22862d68889117e178c2ed85ed164e2284384871d242d228610682110416228445786f3059e069444381bb24c52c9e44483fd071522262ed820d041e17b41058171164e1c2c448897d059e0b1416c82db11120694443888b10d222ec1fb82b10566045c3678292964f0834108820b070a4fbc1d08b25862e05149bc4b238b1207dc3abc3c706e61d5c89c4b138de6414a485c90b1cb209fc13d8e52960f16948cc4b018b12498257fc54927a92bee5fd941921d12bde43c888110ea225257ac5e30bda1c7429a4af38a7a208a578d0e127a12bb62d2854915a316242db48cf915e43f445f487f841a083c1fd8ae490fb14fc41148478a921c8a140c3e3221651b20c0c401108e1ce20a4c5ed02920fc42f1871d15a2233c1f983f5002e0084576838903020a04106820b0e2e21f443f815b1e4208f4793487d841a0af4114887d02b63c9a576c1490bda0fc42f1871d15a20834105871706d63fe411e8fc095a305241f8889491a31624a8248cf82920fd44408149119e0fcc44548cf912216ac0a483f107b64d8c15e88d08cc70a8414f8eb28be313dc2484149930a0524044c20d041617c40448cc68293003c1078017042205241e983bf0cc62bc457984068cc70524007801d002e083c10883d3077e00ac062820d04164fb404983d3080e15b432d87610bb617b438780170afe15d42f194d1242645b457b81b526c905265688aed029210142f185db0c92196c36e86631175052657688cf15a2196c2ed800f041e005c2f68211003a0efc2bd856d0afe00ac062849515ea05243858af7038249bc21c4af7801e005c0464af5801e005c579c38901190526007802103760522444c20d04162222576c887080e0f3c10685ed04161724a208891042a082c1bb897d1f7d233e5688aed15e60f3c46785db041a17b4105870b0349233e106820b119e09ec6fc82471f692bce2068aed841e084457683bf15e3082c10693ec95db10144f14453849237c20d2c1a508a52b9607082b095a3178c2ed8649012644444f1840515a22b944434aeb9f5209247ed4ae9841a082c5514ae5842a235e106820b11ad2b461e7889095473f941248fb0952f3ef413c8e6e93c7083410589b78b9226162f185db0c9126060748e4892fb1bd445f4977841e08441e894e900e60efa4acc68b07b253a20d3d4c711690696129823d1c0d06660cc819d034e06a46da41998332383c0cd8dba833306940cc8ef292a7254c4ac818d03323b5a4acc9531b7606146e44953833a069c0c88db08f4f0f44007820f041600743d394e892a31f8c2d694a6921b3d0c6e88f5904823d22331c8bf0cc6221a323c5e30bb6083410586470b91236644c81f310d1233e46786f511b1242e13f82791e952416172948c92071c14852490189961324259897c91ff040c6ca48f78e2e25b2469c977129e254433089528c270adc30982b0918f185470a48c5856e504c337441d80020eec20e828f0d9e193a45cc013001202fa459c3f5278522b65e481da914f0ba49cf48a1828a438a44ec2e9070a0c6a339c2710ce521ee1fd80e103c521c61bf93f090d718048a6410184d204023d9c26922b20406158910d02020a3a144c1ad0f661002142c28505120efa41ac09500820042415c705280650aa413c6510c5a0172411c5850b6d206e2d692869027164c2e1480b808a33f421d860d0ec1025e329809708f5004600890e48ff700446c247af802234723c2c01129a91e0e00891688df700446b246a780221bea0bcc01102f11a3e00887ae8cdf00446bc466d8022350a332c0111afd193e0088c1a8c2700449fd45ef80224e6a2bec0111975144e00893dc892f00448ad4429802219b21dbc0110cdd0bde00893d6854b004490340c18022472a03bc0112371017600885ee804b0044012405ba2da177423d40538b12168c214403380a60304019861300ca016c289805301820bdc1d883b70a22017403b423780724b9a03bc065046e483c93b803907760ea4000828f0c7215f42b5873d092e)) (q (ReplayFast.packedGroup 6 0x1e8e5de824704a63a723cfc24504a2379a357c39107ee1abc46a4799930a21e2144c1f9051119ee37a88e88ca3154c02b46178b5e47f22fecdf30bfa405c1208e348bfb096c1218e048bf30854181453787f24eea24fc8831ca910ae441842a864b13742a6853285430fec570427d98ee011c2874203a4b653da0cfc6db0ca21b72040c065007a183c13e40378e9e14da018c0371bc600c43cf403780623e5c01b82551ea100de04080371eba01940188f97007a097c33d8f6d1afa14d2040c0370649013e17793ca806f00c41248f96806300c47ae8903009e378c9368f85006e00c47ae82a11ef60204767840f1dc23e842fc86170fd902067b68031048a3d7201bc0371ea2181404087f51f09020615088a8809f00c445d403791b200c60188de3009e00dc467404f8226378a01bc0311bc6489c78c804f05423dec232819f093e3b8401b862901021e643f785f912f9067e0188de3093e3b840cf81871eda489c78c403185423dec24f8ee1006e32ac3768f51040617f474d8e5d05423dec24082791022047c3d182510fe23db401890a908c23e3a2fec2031cba32ac3768f5100ca20947ce827905423dec08686c311c217f2101c0390406045c94c42039d3600e40328979040617f68b88f8484073c6402a82a11ef632ac3768f510bfa18a46ac832300ca127c770844d103a3e3c1018cab0dda25647a8497da41a3e824bcccab0dda3d44913895984a23db224fc49f12b20cac6f14959893e3b3c1298f50893f127c6f188cf84ba3db224fd1c301f2127c4674903847a3d4246cc23d1eb922d63088e84914707049504325a4323d72150c2a11f2e23647a8804b114622d474d8061064a19ee12f867a864b0a847cb88a31f1e23647a88325081e240a192c3251f2d240e3958fa09147228c6f148b5916a3d4446cc2a104aa3e5a467d2191f0922d606488a31bc6233c45a8978919f0a847cb82491eb9228e150879f84c23e5a192c8a31f1d0a861508f8524da378c3cf88ba8543180c94e83251d36040c251924b1d363e741508f5d056a08f44ad8f51116b02cc08f4325864a018403588bb1bc519ee1018f6c864b22d47a8867b1bc632ac19288bb848e3d7233dccab064a3d7402592f7254e19ec4a6902107aa22ec6be813f0c9603049a648bb848a3db245ac23d24963d72457c03f259122a62268f7a91471cc47b648998b121bd442091388eb318042ff8758912b0c449714893807a4a82448c1d3054a44a2445c293111300bc24c47b387ee09a4158822d0e7a0f643d982a5110f074ca2b47b387b21cf41fb82692252460c3d9488186e60082142c001050921a62a789029057166441546158c86028222ec45d0c290c9600083249037153440d470187a24ac215dc3d705750bf62cd8700806b0bf401a48338b56543a107c3ad041d1bb600092ca812f123404b467b8c0a5142332c00118d9198e1b094488c8f00e48784297a9820a5a2f4c1f71d4910761e49296860b000418242638002098a108c67b2949083e1dd866481df0fc461640bd85e21bb2039d44f0fc5008644985b6802f0f643459346801f221c007883300e5003e0778887002e003c1e88880801f2204007802111164c941f9841d16a9005e0778017110e083c05e821112b2222a108c2111115083e106820f0742233c4454211a90a191a077c8870bd2198c077889880e70f6403982108cc7221c331883387b22d823d3c0b92469198e44488870bd22262323c8d911122322108c20f0422191c57045e987a253a432d80930bd2198c369820d041e0844105808916d60efa331c20b041e0f44a74828f0bd21a0ca1d840d07e22254106820b045221e47da86cd04a6198c08b8e088bd30f445b280bd0f4d005e44385e9002e0f44a74883310d1198e3318ed1053a408a434c86907a222bc86a85e30bda225457b871d0e2e0fd4656897690d3083c10583d1051e176c2f6888b11221e9c05e80b9114625f43858869116a12b445448698ee63e8a3d3c8690f4e0b3445d4017910e005ca7483d91103222444c4017910e2264440801711112b8639e949491031a0444448338d02005a2f4c833110e08342f488990d2a2d541e8873d112e02f4367888092b3083434a87a7290517a644385e90bc608344ac86950f4e1ab24acc8991067221c105888907b220cc00b48e796264fc246ac20d041e0acc158869911a9235e6298bfa910308347af820b047a3d4a3d4c6a51f3d02f62f485db041e082c14787a929d1005e00b8b65113202f443f888b01df0b2c45d40178bd2178c10686ad002e0ad406488bb1152436c440401d95c22d3a00bc017003a03c42f485e30d5a03ba43cc20d11ae08f412a901e8d5f226444081ef10f1191e3238b65017a178c2ed85ed0c8a1abc43f83f911ce1c741c88b4d16d11abe10685e30bb619143238b650bd21abc5b285e30bb6191400b85ed04161c741c88b8b048e08f412489591be12e2e105820d235a178c00b8b4d1f5609846f381c1054e3ea422d916d1f4d2d362f1820d002e23b44acc1b5038245b429a46af87ee1abc4738b6904aa2d3480c48e78bd2178c357820b047a09247f18959053e0b6c4734b698bd2178c357820d04163ebc7d589590d820b1447348f991f208f41298dfa96cb178c2ed820d04162d943228b6916d7100c2e44b698e7a25de4bb814896cb) (q (ReplayFast.packedGroup 6 0x36cc6ea81a31bb530c625d84cf150130be2e992b48af715ec2bc4c2b83a645ba613d3070525114e03c8452833f1b6c0cf86b6819f032c06789ac88a723b42298de6962736741248d9880ef0fcc1e887eb0dce2c4c893912523de01da589c3f304d2502c3f580151625182e14a860b051d15e62bc86eb077d308e8a8805c8e9b44d43a64c218a7a297a434c59910d130761ea90f89787159c66642978866183414b47078e0e2f0a60dc4dd0a5e01c490a4b73a6de2dca60bc4b9151d30569e98a4e982728bc3468a24981f166c2f14c0b8a7a29f2603c5470a7a29aa600c54714e12ff61b983e300412fe629e802097eb2e4c4dd4bf1897629725f6c54715952fae2c48a6497cf161452f4be5885e02ec24c4b938976132c534489182d616c44489204854309a41504901897624042678b9297bf0e344028f6e97bb0f0c51e488b8176222a5a0c1d32801272e1c688052465049e09389328cab195404d847a900b272c4028b40939720144e54b8982fe05dc0124b4b871a3dba4e5c37f06e6272a5a0c9d106f22d025a3cb8916961bcc5a34bdb85e6177c11c4bd987c6205466d881e90bb159c42e4bcf8aaa3e42344c2e906b119de344867700b92f2e1f184089793138c29c482787f6209a278c13909e1142601792e30a112f1602d8580978710b4a914bc1a4324bbc8984bbf803613949844bbd82e213125ddc81f0f2651825ccc16f17312ede340910c91030f0c44049eb8a9214f44f5453785de2b820f4c5b107f607a40f381750a6d2ebe49b892f095e24c25d5c7ed12512ea60b885e6973b12c45014b9982ca00925cac6f306da44525c7c93d03e224525c6c6f717174dbc38b836126512dae036802496d31c5c8f0936e8fe31fc47da4b658b5652825b0c33f13c6125c159414f802a00240a74b55830e3bea5a7d18b10292606174822f13012d362a086f70e752d0e343867500b90c0637b813906012c4e89382f2960322e48e64af78f16201a579c63d06ee1cea575c3cd0b4623ba574c08f04ad278e39f91828f1b04d4012441388261e32403c413100d1f7620987dc8f17104c3c548c58a9618ec39c433b87e60f44134833b22311c0632d80930bfe0f4438082690fd61a5433886291a5a017439f833e90630fec0e8868307aa09a466292df1a4a225c05d84972196231236fc3651a1517d620983cd102a205c86b90e121d23144a82874b0dbe18642fa865f106127362a48c36936f513c40a4985a78208cc037929a92fb435c92949798a2620424bbc0c90dcd25669988903a23a4dba3dcc7b9233123d62c98c2891e70dfc01048efa662450c579432d8fc62054426840115a21cbc580427d87de073c86e90d7065a1f6210ec21d261a09f2474c3c7263a43442fd48e184d20fdc87a92b31a4a225c117851291bb0eb48c548d98f6e217c628942d0e2605542f3402387e20e0c01148d78c1a10ca46ac31121a5233e1c194249193138c6b648b78e421d22455c5b1076e07aa446c88d0b6d227e46081e48827104c45b88ab0966227a460c0dd01b2009245ec0dd275522961148334851304e41444413882616b446088a5113e204c3b988bd096a22aa460c89f095622aa44dd0e9094a2fea209c413113522c63b985c490ff16543b885c0882716b443f85931192227c467854d117a22c420985c30eda2302467d36b10ff21fc45248c9915612d444f42898dee13ca03dc07b0511104e2a08412864b16b419242f785ee0094217850a91771c1488248a9808a1ad243fd20910fd224629886310641220e2ca888290ff21fc4588541113d220e3b685c090ff22c42d6887f117a47f420988c090ff12bc455487d86ce43f243cc6f3236521ce3b9946e90db0dfc42bc3c727e115661bf90fc882f032409044138826105c27ac6f30b1a46cc60244f389e6156427a4835906a033c0658ad6906b2cd40668aa68f831f0457548298dde5412413c53703d520762a489d6902309a41d182ef0522443402180248abb437486b88d689e314fc9a584f110ae15743f0887c900b0d9c1b683611399127e2ca8760885710ac24f4087810e0a9a3fdc04128fe052a3f9c5af02f2079a3f6c589266e4dba3d9c3e3078e1c8c2c484010e521cbc99594f28f331a0c89f4785848e094c7d947539476264c09c8a6a8d5f181c329805c801f003c3d946a7801e2242347c00f106919ee00788268cdf003c40245ef801e1fca008c00f002117b600787fa8bc7003c3c245db801e1a9a0bcc00f02f115f6007868e8a6f003c3374513801e17ba24bc00f0af910a60078828876f003c28942f7801e125a152c00f0851083600783b68417003c17b41a7801e0a9202ec00f00b900960078024829307c4a8f408980962252007c9e3029202240078811034e0b4435788728113083410589b70bc6176c3248088834f204429b88dc811320440a48089070a069a29bc2bd001d069e47785e30bda1c7438b81a7041a08f412a901c834f08341058fe704923eca044c20b041a05243cc8811001e0b4c47982bd11ba14dc9f5808905a209cc3f6887f119223a410a85db0bda0e2c1fb911111aa1d4c574867b034e23d229bc1490f321b441c583f7282505263cc85e302920f445a18799080625da0d3c7990eda14dc0d346af90fe1abc4644811859e003a3f8c2531c111fbe1238df88fdb052443982cf10d9) (ReplayFast.packedGroup 6 0xeec4f4802701a350cc50540278b4a27a42c3841f077616941f985b3102a437486b947d233250b457d8c51074a0554389802714ae1dbc958838f105a496c2aa8534804f0eec1f9881528fa435c86e8afb04e209bc1d28265139a513c1c1822f045a205486e942d02ae05640aa90d718a243a45fd85a52332205c3f0858716a21dbc2ed814d009e009401382090a920342104c713095a3382068c6190a0a1f341f781cf16c211d406886a10fb61b8421383c9073e08243c58413100e136c2128288884f22142138a1a96c328646528a7c96a312b454149cd8b4a0fcc134947d13992ca62db84ad19b12aae9b78aaa939b161c4e64b158b0e107a4f4c3bb162a27a42a485870b464f542db881721c24e8c9e88a1121aa283a58ac9e907e609a42a48b15102a12b4a3e8a02962b161c6214b0fa8fa4d7a54fc11f024200e4062460b84d245d4894860b00022d824f0c9e11329157634f8ad887770eec2ae8a2a93cf07ec497455d877626542ae8bdd07ea16c40f3815527a60eec5268a73245221843ea836d0e2e22922aec55d077626522aec3bb0aba27860f88a0092072e3c0fa81fb134513e60f889f68777190c4f08bdd0776519427c8cac8a531dbc1e9875b0d020a5492c829089f327a42ae43bb8776157465684f9095a2a0c50c8903149d13e60f893d319690eee2ae8bdd077651c44f48cac877732b42ae81f117ea2f741e885870b66279c27c859d153e07441fa85b127be079c3cb840702ea23040d3838f25a6086414782930776328c36786d30b02138c294852b0c6e144a54fc9fb141628149d385a3172913e65ee855d0b0e279c5fa83d113d207441fa85b127be079c3cb840702ea23040d38549071e4b4c10c8147051e0a4c1d983bb19461b4c18f84f90f8127a60f88cb493cf07c49e990d513f2282c89c89df999e21321b4c36911490fb61f6949a93830eb461644e189c224ba4d5c6b30eea3e7a2aec6150aba28ac4d5855d17ba2704a3293d313d22dc42a486ff27a9270653984d1140126ae2ae8bdd1356270459485a10b121d0c2a485b727aa205440b8b1521ba435c8708a9f285a31449e881550e26179c58749ab8aba26ac9e983ed0b12279c35284b313be46324f3c9e715fe2db24d5cbdd0aba0fb42c48b5113562b3c3528caa96a30fb42c484d113ce152443a8aed2a1a337c5b688170e26055487085e727a22d422aec55d13c312b4516455d8aba2f742568a8313c2168c25685870b6e205486b8ce327a64dbc5274ce38b0e168c2db881721c2205486b936f27a2338c4fd90d513f1338ea868713299a0554670ca4f0bce28fa66ec5491311336e2a48996953f43849e990d5153d33662a489ac99ab19f468949a98a8e15244d44cd1902a333e86b922914052b2e1e589f88abb15744f0c4bf095a15244f0455d97ba190c25f84ad145251942c385a30b6e20542ae8aca850b0c6432d80930509333640a90d713ee439c5164ccb8a9247aa636c53d1389211e4238a7a955301245544b69801231b2380c3e916d10c061bf830083471b4c38041998332068a480c9012a290a262a282888fe70fe43f94aed83e22bb25e5c1fd1795331e0f98cee976f0f645db44fd80c213f24bcc0f312f1098e88c826907e644a41e882628833168c20c4cc3912e338a337c3d50cdd33061ec86810ec132fe05a81229973162465c4cbb895a161c2a48cb78b4a16dc40f879310da2a0a65ac4ad14052f766548cb5196e2f7465a8ca907c61bfc65e8cbb13ce168c4794cbb997a1bfc1f185a111e632ea65ec3c714f532ee2d083e3138227a41e38485065932e61e388f38a9223ca5eeccb519522f7465bc1fd132924664f384bb12312f7665a8a73195212e44ca8a7907c6168451586a5057e0dfc6558a17221e535ca768bdc996b32a425682c5145932ce2568a80995b12b44cb490392064e8a654cca914b532ae2a4918c995312b452e4b1b94c612e452e4af789722c6a213c289084e109457b4ca58dee04e49db4ca384d609b423d4c9fa86228ca5cbca65172e284a64dc3b703cd32660d3811e98eb09a463a4c978bae177c632c26918ca352a64ad4a9281523ae04988eb2251323e49284d11261322e63d909c990f00fc21d4c839eae091c6ed49618d3a06fa4adc9610972256a62cd17318b20a4263fc261048e407a33bc26104a63fa219fc269045e19dc19f4b5596aa3caa611c7190e36308a626cc4d0a6931f69b789d298f3044c0818dae98eb08b417880a9077d319611186cf05211fae3f586e706723192627c22f189d31b60068bda98d31d5433a930898cb0fcc1348ae118ca1aac3ba4c6587e609a41e891ef077e1ab4367889698c71a0c8ee4979812603dc475c65b11d50bc6178822f12f1318637b8ada84c7098c1474c23867a308a62fc565243d03061d981350181316e2b385650a61315e1c7840698a7175c8974b17a7aa2c5a627c71b06a93136271871c9553214478687608a1700fc01d850a953f2aa49e88a9e817b138c05e4c49a4324c3c1aa4c4184562172027c177009d02f638c80bc81f73a6407d8de0820f041c2864c3f8a6a138c890453f933a14fc5434c3da8a60a52374cf8904923d5a2bcc3bf0af21ba429946778e7e19dc44b4c3ba1d630ec126931298773d2411f8f58986f00fca7e4c35879629123ebc26907a21f5c89f41a3a402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c439d49a58b5a16fc2b392190a5d247e9049353133e2664602886d909a435c4364415908e266c051891f2632262c48f8617132e267c4c484152745247e4cb84ab054d23868c8891e86df16c464d40a3908e266c1b780a311c21dcc9b448e18ee651c4a3783f113d2268c4d689a50d4a1c5c7cf921d0061028e4ca836f1336211c051899511c24c644c388e113c21dcc99283cf074a0fcc4cf898d0b1e2c3a051c773014523864c482bd13150dbe4cd8847159e27544c8836f05b2243a433d353133d0dbe98c898726a6267c2d58b0507ee459495987e3045a215c353836f07aa238226ac5ab07c21c5c1b38c91272a03244308867056a1f543c9822709aa0cc2582c8e9131d2756582899093a7274c4df436386c62752582c2c513152bee9e98390959f26441678988957753048c486dc955718a415a49e9931613444cb49e7a91251e24f0c771267d030e89391210061028e05180c293a713444eb49d18062440c7c687251f292736184943e939745b419094b6919b0e4c3c583908a6f09a41fb8536918f536c31088c6919318b490c82b48e1b0ddc38648b793a60d9c4eb488586d62742436d229132d028e48780a31311211e4ca899d095e265a414d44f13591f9e2d588e88fcb28f409c8a748fbb166438287e68f67438441446ff8a9222322fdc26f004917d63ea88a48bcb0e0c95e45738bba352a26dc26f0f150b9e17387dc898f12e451f43bb81c2504443d433b90f623342b980e107f607443739159067601bc355823881a3034448c4189878e0f8c2d187230f660cb43f290d721c222dca79417b965e17ea068c0d1004e1382068c3bb004e17940688189108e0fec07081e302f605d499e85b3139a221437f41898bca16cc06883bb004e27343be8a01108e06244e5880929ae17d20c4c8470bca03442d9877d0776009c4e6925f10da131c3f188150312535c52d880909b5131e1dd85e50b66009c4e6925f01a21df4423886d07ee0fbc2d190dd03ba0324263887184de2a7a436c3f704d2131a423c5e50b660eec01389cd108e296a0c4c5a5083d03461dd85b3004e17944e680d10312038499e86ff94b6293450b837f078a4dbc868843e8beb15249ea8a4c8313034435c85b30776009c2f289cd0536280446485f503121f8c52d8a17078a21c22faca010dfe17d2068c5b30776009c2f289cd01a22edc37080b5015e278446440d1877603441fd80e1267a078c0bd886c81a31bfc2d185b30776009c2f289cd01a2107a4f0c3fb01c222aa4e6c01f0bc103462f283bb0b661de4657925f08ea43d406885da9233009c4ca45e58bca009c05045e5804e0eec2f28919139917961dd85e5004e273400f89e6939b179401389e09233007c48c45e5804e17944ca49b795e2205a112c3ef044a50122f2c3bb0bca23ee00f8bf49193009c5008875149917960138a730bca280437f83ef0a9232ac25294048beb0fbc2a48cab280a12942fa4887879a25622facb9f159e23ec58285890bea2bb2442d159034e0f64893810090db09a4a054027804e2fd2209c655082611ea2fcc379079217e2013c0270b6223341dd482d8b460f8c479481d8b6651ea013c02719591f8686b90dd285a2bec0aa91c48f170fdc8e045e5a8660eea263ccaf24e611d2013c027095a131c498441384e20aca152c0db01be00920cbc00118e90626152944e81a3169440a881f21ba1e4c8cc8a4910da295a013c189004e065c0688413141227f416b89f4882717942d28b150b4a205420990dd2332292416b8a1081a3065c01380d10f15136e1f08409141e0b5c52240d18776065c01385e50312034440f8793136e0d6c26d93f1078a1f6e16d8a1e89b7284c1698a62832f009c0c4819709b616cc2f2877d0bb70e4440e44db8b6617943be80d1072220b47b741978776009c2f285b324be06243be8caf09b5062601381890f1606242ed80270bca152443a8a4906fe1f6a0c4c7e10bb60eec2d980270bca062440e8779176e1a0405a8885198a53b455b843b032d221601385e50bb606242c385a31652205440f90d70f262aac5e589fc903b2adc7b741898776009c2f285db0fc206245db80b50d0216942c3881d198a53b421d8197105a16dc25689ea905b2054623837f1491065e0cb8f68903b0eec5ab8681100a3da4017819788fe3d820c4c3bb0b661de47b78197031220520cbc5a50b0e16dc2568cbb1039062686e90d7285a2bec0cb818903263e4477180f91bc91f862ed802707211f6e2d28587029216dc40f8793149210fc1e28a108bb7176c65a478b8f160dfc4fe478b8bca15242d185870b6e207c3c989fd07c610042f1c3c513e9176e1dd80270bb616942f28587136e107a2edc5db004e17942a483bb0b4a161c2d985b7102a0a961c990d721ba0fdca3e942d18a22bec13881550e2608bc10588c9054a178ca15855510b91b8639e83f704d20f645db800f016a02bc06f88870049184e4db85b68bb70eec01385e50bb615242d985870b4a16dc40b90e1102a435c86e877915f643a45fd92191f0e12a465b8b968bb716cc3bc8caf1962136e87a847587263dbc213c3750e1910969ea8aba8827205486e919914a9009e0138642873f295425c8a4e841312e450c4159a196415432d8687012633cc69281a701be184a068c1f10b4a2c52013c9e90776009c0f880d0804f) (ReplayFast.packedGroup 6 0xd6c0f581330e0a50ac182831f076620ac1474133930a4c6c359813303063bbc7ad819d0aaa404a0f5c9a307b2030416483f5080e0d6c15190d500ee51940e8873d060e0c3c13581eb028e17b20f5d31b0d66060ca17823302663ebc12a864b203104ce98d8133165e0fa42d3876910c21e441148b3d167218f438b85450e7104ce5b7813316ed05e605a8cea81830a8c060880900ee060c11a82c902f20e445a88ffb0b6245545cd823319f201bc29c80091c2653c45aa4179a7a60b22060c0770306268c151877d0d0253b4060839102f21d4418481eb043244b416485b10546268c18483d906020eb414a80af076e4f2c44f4301859207444d18ae105d709ac1b741eb93460b240e882a300ee060c1ec873d05220a4c18b8ca3016a53c42d8858082f301dc4d182c903060a8c3be80c107221a041ec8c19043205e418d83ab07660bac14a88c1015e22aa0bcc2a3134601dc0c1877d059208d4a7680c107221a0460c82191982159452983d90296031c00a823302f20eb414a8fd51e4a07ac0c681e5022e37ea0f5c077030608d47aa4179934633042b281e70591030616481d1054601dc0c189a307b21cf417483f919ae454413580c1041607ac10c889502f21e04319834e83d70a8c16483f9134607441ec82e922a201dc0c180c104161c0c39e8cd704d653b43408293016a05e40f58301257a308c34443018c5218bc36b41eb85d20c4c0a5878106020d3a060c73d07b2335c13583f905d253b43408cc10ace159418c821902f207ac06e80c1061e14441a7431985264cd405a80c703cd0b2615189a307b21cf4164831904d250941f9815886330b244d189c1173e2a2a164ca0700ee0b240c1953b16510b2615189a3001e4354164428587b21c14142942a8603005495d400f8e7a003c87a80df0d4d0b2603b81832a762db450342a385460b2448f8a430ede268c3ad883700ee060ca33814d162a01dc4d1883728ee294c38b85291df10b264d182a307e2247c3b7946e8547268c151807703060b243708a53060254ec4ea8a4286032edc5ab80430dc209a40e880e107f6325415042c9854601dc0c189db05920e343be8a53060254ec5ef4301934609a402f912722422eca164c9a300ee060c00780e10efa54ec23a42a394c2290c4d18077059234a418c83c314620a8c2cc8cc10dde294c53f87170cc648a2151c077059228c41b883c314a62a14172830105461f2a18cca8b059628c2164ca6100ee0b249e995388593290c51883e300ee26542044077934601dc34082c90f4e4b3418c94ed20410c6603b89a305921e9c34092cd00964b8c88242f385260a5410c83ad04d615f40f381e30ade037409d80c0859326f453b40778df20b2403b404d86220132164c9a3050f1a2c05c8293220a09d4207812280ef268c37c83d901464b0403b947126d202441c48adc80ef268c1ec86f901464b0403b93af0712445c1d583ad07b6312c35982f321a6424414382c917462cf45d086a506d6413423f902e85931c5c582876510c21e4438b836b0c7a0b249ad902f0e7213a459c42f387b21a1c3a78d2106320a2c3598287165a2e8c59e8ba10d4a0dac7388481205d0a1e5bb82c9163101de4d183d90df2028c96082f3016a01dc143826907e60a44111851d8ba644946a5428793460f649608b5c826712bc5ba4077934602bc1ec92c10e7a196c1438755012e024c5ae83bb07e62b8403b80df022e069c0998c2b025e31a40e2851d1fd6001c3258c59281a00c48469073089a0a9a5aecc7115bb2b74596c2c916590bce4d183d90df2028c960912905e61be40518c7113460f649608b9f15bb2b7459e8b7716ca2d725cfc2c914611be64d186f9123d27063b780910a53270429442f384d20fcc3eb8ae1001a2da417991270d292e5e9df8b91118102de5c893bf1182021405b812296db28c42688a7e9347268c50e4acf8ede4e924d1cb6d13461dbc99f8ace972b153c26e89a4971f23248b64b7181b64f62177c2ef027a4dda4eac79d140d268e4d18a60917b17bc4ea417387f222f40b981e296db2a2c1698a1c96c31c44967811882e705cc599c5ef023d2c561af8b14965b2ccc2578b2c96a33f545294b2f84522cca594c87514a52c561bc8b44960b1a74a3a4795872e1e52567c2bd14611b7e1ee81ef0dbd09c6138913293d30f5c8a349e18e262ef24eac499093610bc23c802486b30efc15583588d0b1a1460749c5a4a20d624deca7f095629b24d2c891277d01ce039840093470b3c50e49958fc6435c9148a7e923f247c53b43bb84d20eea4bec0af034e2e6404181ca923f247c54547e192fa1f8248fc4af14fd23761d988dc8777110c1fd83ba908f020c012413b8276050401241c9810607222afc54f250d10561b0855e819f033c4e180cd1345028e20a899b0146211c3b98091123e0fd49e992890819247e153891f1329067ea5a920d033d247e255899690cf16543b885c28c2f0f2c4c644159322211c4cd80a3082a482460186171332301442690d727a6263c98f89968c2f267c30b8c02882b26544cd92091336028c4238415123e4c6443382c51389219e48f93d310ce4c64602884d21ae0b144e1931f1379247e904891f13160f8c9a9899f13321bcc602884d10a6435c3c889970b4e4c7c3b38769131e1c4c34c83f722620df44d2853b11e3)) (q (ReplayFast.packedGroup 6 0x26d608f93550245240e481897f940625f625982a69207240c33f942b123e19fca158bf5116e25544adc53d057e2a6a4aac3df231a1a9415f8a98923f16145024903958a12cc56148db996629e23d9c5890b0a2b6a2c3c04d0b0e2c6c0fb8a09163607dc18445878392161c58d82cb0bdb17b454745878f66072458d87dd0b0e22ee2a4853d133a21a45434587950222ec0698a790b0e17a245dca8101a617a42c282bf150e22ec50f47dd8972132453447b3809a1d523b2c4b315ad1d5650483098972280a0edc2611f3107265118309009a1d540e481db07120f3c3a185b30eca1ecc0489117075a1dd49a688db14551ed629e86f312fd1ece4fb8389079e16243da8145141a41e488b8a2507564e2418d87b310bd1ed683c8a2f141a221c51241db861207241c483cf0eaa162402689f70b4a2fd43ee814511ba445c1d583db062e0c6c10c86ef1722153c4be81c704ea055432d87b503b523761c48145079e445c1d5854f108b48b487647dd879e16249608c128eb716cc9de41c9809a1d6c3ee408989ba2e440a283d5269a1e9c341859722ae49bc1358219117a02245cc81c88fbb1d542c48189144d1d561848755146a2b3c48f476593ee07d44924755809a1d543adc9f703ee289a3aac3090eaa1d9451a47558eaa01344fb8a35061221a42d28a270eb616dc40a8bf527aa1e041eb8a25070a23749a68a2b145a12ac5144781859e28323adc585145d1d5602689f7146a0c2443487550eb51d9643487548eb728cc184875b10d22cac02685a5199a16da3adc5b30df228cc4d18af68eab14f451744bbaa2e0342184ca23009a1d6c184898b09f20344a8b89f70eaa28d41f882e907062d3c5764309809a1d6c4c584f9097616cc4fb83090eea19e43aa43098a9203443c088bb0d16441400b952106120eb418887650ea91e063c0875505d20e0c3ee47818a921d541f882e907061d962d28a2f169e208a3aac875144912ee068898b0f0227dc481875515da205401189030eaa15242c4814912aa12ec58b4755aa2e1d523adc04d0eb6034451385b32a761d9442285ed139121164dc89f68ecb16cca9d8845144e03043b282cf13691d9633f942b141a28bc1e28764908b16cc422953b144e262c4ad89b98b4a0f8465c8a3492b70b6c553484581a216cca9d89b911764414377884505b628ca422c95b137e2c8458e85a310460e0431e88449373289c4d1ca0d05ae28ca3adc75b124926161eb81528eab1d544b1495b8a9231b248fca33097228b23c0c78112b50136026889e9233177ca23404d809a247a3a8c751137520de2e492cf1a1d172e4c681fb124d02de4ee89d90b9626e2026c0b7009a4ae44ed482f8bde048a3e0d22913450bae2588a5c809b02dc5fa804d132e246441b82bd05d62622026c0d113b60fd42d987c12a2e0134a8b882f057a12e450f482f95020b0c50c47c1879e16cc41785a301a20fd41e790d513d20bac3e082bd14411f06914885f21c20fd44c2840d01a216241fa85b30b621e5c0f393df01b205d41db85ef024600fc01e803b0932196c36991b10e961bbc1e6929519ba15543e049e9937a293c43087170faa0da40aa92f093b729742598a5893ab0db44bf49cd97e224aa4e0c90f0976265a4ded31d149d268e3c78a80809b4414345804d2a41265651f84b9148902de05b891f947e12cc51d48b781721a0c4d140b7816e227e51684b3145102de05b8bf48e4f2a1c25c8a7c8b37166c44f417987fa0dfc45b40b782f202dc39348ab942e12b450c482d949a12b452747278e4e20b4247c2bf143102de05b817981a2247c1fe85b302f21df4404848f132a22220bcc0d1115605e448f49a3a9c21e9a455c0d1123e19fca1588ab132b168c4ca8585057e286a4cac1fd07be23cc65583c50d4a286248fc91f132a0b2c4ce4995923e0f7c0fe85a30afa32e460b491f87fa16cc3bc891f01a20f54136c68328964d3436e826d2449247e48f82bf14423374391491f83fa22ae15f8988913f1c14a1584dd066e454a340c4b9150505e6340817929da02e49668cd5087122264cb883789722672416c4ad0966299a393c3d5172e4eec05a82190e4d0bce05c83d50d060bca413c3d507fa16cc341934d04da209c35b86232379209e3bc944a85d70f54341934d02f20eb4175478d972e05045cb816b010a07123c0c4cf09762cd23b2c58510591d6e25d8a2c8eab12ec59b4751897628fa381c589148d1be62cd868b13d11b8625d8a188dab12ec53e468787ae1c14a1c88088b43168465c45ed8b1206222bec99719722a0a2b7c0b90d0622243d342f78b2e0bda294cb13048e09847334511810a06ec3c644e9a7524be436a4475849e3a72189c3131bea3f941278fb0869f0b24a84431987464aa2189c3130486096c7034313a036090471c4301993a2ed412d8c8885931184236846f1c310a8e7c58ddf03423b72150cedb1da606546d94287809210da142c00b17ed08d60c183928267005c1d683d9080d01de4d18077050e04ca0f5c0b90d160a4c01792cc8267268c03b848f0efa03061ec868b220a1e9c9a683b3075a4b340258895005e0a14810407793460f6439e82a30592074403b826900be03841fd82a11a4a040415890cb016a069c317806f1686209c4e6856529e901de16481d1054601dc4d183d901820fd4a32840721aa) (ReplayFast.packedGroup 6 0x2de09981470416106c17a8023134216942db881721c2076c05b820b0b4a16dc40a83ef297a00845ec835b289e263a105c5890b0a27ba0edc1470266022420d89870b4a16dc40a90d721ba50b45fd8c5121d2055438985e7094a0c220a3c0b107ae4e6417a80230dfa188424b8673041619fc2d986d70c52155435e41338a92076c17381330e4621d417a802314920fdc50982f5028e008a183c4a514b90b9e0ed887505ce076c1f785a5026602c417a80230b660c1c19586870afa109625994ee865716141678a1a860f21d41f785a5280a463447980c90d3252f41e286730cfe284415a822f181d0bf61fb822d0d110b9e09985b305ce1a1c53242e783b60fbc09980b105ea008c5328be70cfe337c8c68c2502aa1a643898673149226046074207845e1a220edc1db0266106c39189fc83b704cc20d82070b661a1c564895b03b5081e48f89fd03b70f8c2d185e311e5051e2c485a50b6e205486b8c510e2a205c8708149079a541402986f10cbe076a099c54921aa0bd401183f30266051c2d285890b6e205486b8c5121d2205c87081490e2a293c50886a1079a234437881dba1ae43740e783ef28fa50b48748c5104ca055c30c820705ce1f620a3d0d50266162420d8aff13f504ce86a81330162545c43a8a56826702c4a8b841b12b615249ea89a8816303440a3853b199604cc26e87070162192c04680650d5902c60588de50c96076a0a3c0b1028e192c7cc824904aa3d7c4498f52828f02c42d9890105ea008c9a18bcf1bca048406f81230bde04fc0bb839104ba3dba058c5b30d82051a04fc26f01b611e4058809e828f0bd401185b3233e1094480841b0d021dd41e783f3284a50ac17e865b0c96024c28f813f0a7e051c183826f004a037c090832b0d5914fe38285971056454c2178c772976048c4d8808c8a3f50ac32d8093241635f428f915f01be048228fc70509ba166c28f926e884b10944f584b90a7d1ba631985348d8343543be46bd9eae1ba4641823d25ee3d1a212c5b30efa435420d84250b4a1af42c287268d7b16dc18484b927aa2952212c5a3123e1094411830909724f5455f46ada35a4bd42ec46858bde1262212c91f084918862e985d50d0917ce86686ac88bb536c463862108ba17ca354c459210519de33b86a88d1b31fc9fe45fb8bf6502a340c6870ef1190e32186bd0d824262321d0a30d8e426a20dc2f511f6008a1f5d12524ad0f7e62685308613205486b8b730b0a0c22080c0e107f6074413483d5083602e46928100845309a41ea93e882671374a1440cf819e2442044c589133d01d62908074804f1a04547402381120724011847d004e0e2432183df0b4a2b3c83c84ad137a2a0c52788610e2e1f543c8836b04521ed419a813314f90f7e0268cb48613293c60593d48267153c0a28cd2814328443468a1a804702240e4804d00460c24050813312fa29ca099d51707120f3c5fa9079222e0eac1d682a7269a21142598a191506293c4438a7c814302843ad8bf507120f7c0998209143d0f7e161897d15010c26044802303920c2445d896107be445c1d58389159e2e441f583cf104e2114a6289ab0192301ca0249ab8242047c04185ee92c3008c0e483090112169464790f70f7621949148c51137a1c4c5d448bb8112008c18481c90eb622ec2688a80917721a44e48961181612e445d40238612013401181f10ecb0a9c25989968abb07c41de826d8972265a011c1c901120c2406889ab2a2e1d941f585a50aba09b42c494050b6e034c01188148abb0fac2d2855d0b1250142db814901a626bc40a4023a1ae008c63e49af8046293a4d5c5e903911d962688cda8bd317a40698a6909922a022f4c5a507d607743dd88650f8115762688a82861302240e4804d0bd215745fa8a0107120f3c1848acf21aa101c1d583ad054e4d3442289ab0ec921162a78145108926ae2598a991572221c569476589662b62184c2a706121d92423c085108d15762ae8acf12b6168c66885b717da161e25989fe8abb16cc2ae87430b0e26aa2aec5b3135e2b7c2ae89aa935f26bc5f684b909662b32347c68f039526be434891f0b4616dc40a90d70f8117a604481c9009a25fc2f449a9a1aa2b022f4c75513520344a8b895b0b4617a24d0c9a113662bac4d745e999a216da2c3c6a50d3a2b5a1efc4d114e5022604482c5039102260448ca8865b151c52c426d89a227b2044c089009a09b40fb897d14b909b64ed80890b0e07242d983df0ef209b419685e893b305142a7923884db0f541368bf48bd327644ee85e8865b27642f4853b065a13742cb81450a1a1bbc4f482bf0a8e2bf24f4d1970f6e12cc8709261057e2c0a196c32d232e302a196d4bd07d6169486e82bf065a14f458649dd857e33724ecc589057e28821efc5b30d0e27241ef84d1181527262c284d114f90f7e1ef85e98bd2034c24749bf81a62972481c5491321209e1d683a10f674d345fa40898b0e0724026808887bf22dc5fa40898b66240c4fe80892a76282c4ad83df09ba05142a7926f0dde277c93043df940a277c60240898f6627f41ef854f104e02245fa495b8b12282a413c2bf13e90f7e4fe890317ea0f7c34180b917ca1686091811f00c202321efc3df057e268454e85a115311ece48189fd17ea1ecc413895a92ab14f454d47b3916e1ecc4aa49b984d6))) (q (q (ReplayFast.packedGroup 6 0x1f8c01182cf28c2283a010c021139a008416a86e112450b5616a802113750cb686e90d71135008601089da862f13445344309896629ca0aec1f70249035e18489fe8043057406b8021113e1344247415d8042028454840d7804202842d985cf03ee0afc4fb40218042008c05080d7024a0c5c50a8a3b078a057218bc125060e0f0c0aec54f28f20dcc0ae4307804612cc51f415d8fc60c5c47341258142280c050858681af07dc4bf408783aa0cb202acb23151d01463ee8a6f09662a02010c05114be14f4028802100aa16945f385b7102a435c86e830680ab02844fe4021810e008c05084190b66173c02880210b6a52bc10a8ea100aa2a544df8a2680ab16d475080f303060a6c4d5812502ca0a9c78d84b303b2035c02a87ab02b901462708051059e0f842d28a1b0b0a131428f85b6898b008c5dd8a0e80a3138402880a12a01014629f80a10989008601080511951008602894d70a76155426a85a507c216dc40f879328c214ec01044d58aaa014405084c529ae14ec26a455580a2021e050808680a314ec050805117ce168c2aa85b7102a437486b89fd060f43a41838bfa8aab014405080230b66173c20c83c9042a297c37b83770aaa29242ae87cd276e04dc02789aa8abb14ec41f88f08aab4dbc42d948680a314ec27080510a7e0f842aa85850aba1f8ca30455da1ba435c5fd90e9094a29f22aac3e10b4a220229fc0a1123e13561e185a317f9014629d80a1098a00861f085a500462904507858510460f145ec80510042135440a44e1814216cc16785ce89ab07241ad944f146d131601189f8883719044ff4419947207dc4fc432d8b2e160423c82f685cf224499e41ff82aa06fe1b082e50e0102865ca80a082c32bc442f40a1837e07fca1a80a105ce31c40b042e798e224aa0ffd43507c607fa15dc37726b5028605081bfa86a28bc50d82bf18e2297a050cc71065a161405082bb144e29743528c21037d0aee9dd83db065a07fe02680a10786168c2c2837317f1058650982c1144d02860b080a109c212b45dc893082c331c4050832d115605842568a5d057e28b20b0ca2b057e296a050c0a102c21b54499416198e205820b6cbab1271058605081610a7a4eec1d093d3004607fc15d82e70fda05b2173d3990dde2e2a0b0d43502c107fe49381ff147105b653281ff1271028663880a102da284c15e8a2682db02840b3c2c50f01058608d8b1a82931f0464f8a2c82370b144d140a1829221ec070816702c2046a011c0b1004605b465080a080470bd40b68023016202842d9801f2a75046e2f7811a82db0bd40b6804d05ce0cb6070814902410c262598a0285cf028417a80b1129650d402642bb949207fc49440b185ea008c058801f02d902c605080b1138207ec4dd416d814205b44bf41db9082541204fc09f1356037c2f79397004905b60ed80a103e2075c3b2816d05ea16cc15d802285af0bd401142bb87120c24048416d82da076e05081f713b505b605080b105ea008ca19855c81630e2417a94250045028617a802302da028405881db13ea0f1415d895b0312282a15dc00f057605ec4fd41db82da003c05893af13f905b60ed82cf03b605b400780a105ae136c0c48a2085af2024a1582bb0d9e135450841db801e02844ec800f01424ebc2d2854f10d22fac0ed832d0b6d076e3f0881482db003c05085a510d205b43ed802705ae076c568854714dd076e40f879306fa533a0b6c00f275e2c6a050c1db014202c420c891f12aa4f540b68a928143076c28f81db1436161400783ef184a278405041db8832131420d80b1001e0b9c16789fc82db003c1eb83850e7a076c44e86fd05d24fcc95e816d07ee05c462780a90cd9106e05884c51412106c16b89fc85cf0f5c1c482e6898b0b3c262841b14bd13162c2800f275e003c61083ef184a4f5466f871314920554262441988325314007853f275e0624509453f94421066058853f001e10649d783cd0b4a0b3c4778a5e8833003c9d782cf14c90c5e90c8418827704ec18b453f94162bac502451f8a7a286a26dc5891441106e9d7800e86c71bcc528432b8de6297a184d4250ef10b9e3b792b08417496c374823883b70ba40b6813b03aa136a0acd41f0c91052643d816702c2110c07083fb010a17ea0a3c6410e6504ce5e4870881630fec9dd800f81620bd40118bf50b6604cc00788cf0ef2233c92f8ce682672fd405882f5004604cc13483d5029104ce0ac81470b661dfc099839101123dbc442818906c5056605882f500462fd4134801701a1051e05882f500462fd41ea8269028e05269a680d0828f02c45fa82f500462074a1283f307aa09a439e81588267034405883d505ea008c13487b317ea051c2d982f5004602c406881330eea4da41ea8269017244a414780010f1623347b7837f0a922fac0a48a48828f16cc17a802301620344099877517ea0bd4011841b01624da41ea8269017244a414780010f16176a099c2690df2441434588d5284902c60688133016202de2a389928163076c2d980b1016e051c09982e70ef20bd40448023041616942db881521ba0fbc8c68c25285a2fec34c871302aa032488992191f0e12a44f6872313ad0b9e0ed85b3016202dc0a3813305ce02241c182f50046169430942e78b66051c044820ba7aa263a0edc41b0266261a0a3d5170d0d) (ReplayFast.packedGroup 6 0x10945fa80030b46014403982250b0d01ce044888d133d01465fa847d00e6545c028407397ea030447283ed17ea000c06089db07860dc406b83e3072601ca1f6cbf50683000c4cb84b313250cfe1e8833f2231065e13483f713c6125c0b0c26907ee278c898822f032e144c14840c1913e2e4c0b081490b46030402682f500a215541a089bb0ade12b420f8597091e1664914885f07da16dc29d853f09ba1e5c0ba850a87db156c2c484db07da4f4c52b450b918217bc28581228b330304026816100a215541a08586891f0584060804d00a215541a0881521ae48a42c3441f8682168ca62841f102a435c914848f150515560b085a3018201344ed83c306e2443c35285548b0f15f4541455582f63052140d1710dad0586060804d09e20a040b0922927a631f2140c281018213c42aa84f1111112e625c85868b0b16241e586f510da1d222aad465133d0a06060804d0aaa13c42d183c3132e1a941404555932213c60018bf4818303044fb80c105ae27e42aa857d09e1155606082d713f213c42d180c10aaa27f41e18371221e1a94501455581822fd400185850ea913c60608bf50006261a060c89f09a203045fa82d70b32155451f448f89e229f2060cbf509a217a4541847d09a2545c060848f14b9166626885878006265a2c2ca0b0682261a2bec5890b461bfa2aec98d03e227e22aaca03136e2bb22a3c38f01210496a3783ad024914fe1fa92f08a7b4f3c90644d589aa267a133c2670f1114de34592cc820311f408080228a3f02e434583d9221913860708172816311f400185b32a7627e405882d689ab07c450544cf93a6269a058c0b10172098a25fc2d7131912b606e929b00c6048223ec00301a10c2632d94b285ef0e1433740038042000c17982f70042000c17984bf06110bce34187a7060e22dc05c816323020bcc08f812308f2218a17bca69095a299a13ac5d30baa47ca104d2d70231058e34187a7060e02e496f40038042000ca8c87dd14aa058c54785b30eea02443f683891489058e10480210006185405c91050d1654840b1831104e9082617b802082c702e4882868b2a42005c13a826b081e4b8c08c800918e203c202ac6ef0dee1d842cc8a5e80072c6c10487dd000628240b180548007058c3ee8021077628cc00185b30ef62a0435987a882c71f740b188da85ef09a400b861484130b6c00185ed148a008446d83d501721a2c88682d6828f0964869400380061852043c08705ed000e58d847d0412000c0fb8a0914060f8c891885f21c2051c16589f6828f0f1c2c4874b0cb6008405c92df2272051a001c47d00050ef61de8a088997165c45e42a192a60a8225dc3f7264110662c6934085e308b4178435d83ee2f621a0c18309750c1e2b794ae843308645b441a38d9a068a114c0b5045108760e98536840307c458341c983922c420a4c18301a104961ec948a815b0d0461140ab83a62efa001c0210776075c05c82090e8603cc13981830b661dec359812514c6080452e8a270f7a1a7c3d08e89015a000c05541258412008409283bb0796162437a8749109a435c0a442098b6608242f08a5b14f200841dd82cb14550826010816314ca07dc50583bb146a2a3c1658a6482c7544c0104147883204961dd804c8043008450a84b3143102860df8a108043008426581470142008c09282a7147608541bb820914e21bd49e888530a9e1f3c10e81631e8a0e1c525420987a61dbca4c41258a8e0d7418381250dea4f444298791098904960928021028e008c60084d50e2e295c1c3854f043a08221aec0210996051c1e9876f0b3250cc960875d0dde0d742a382bd17162892265c1470046132c2a7821c8997008c0a389950c9608541698a6f0c82151c2a78fda89931c449678122841308541bb8fb8828f051c50d82090992051c0108023141e28849a5884d21ae4e246288a110e260e1c1f892c102e251a2104c4cb00420f4c104876f081650cc26485a5028e2834a508a108997051c2654209828e287c0a382088997008c50744c98142051c4fa44c586ee2a820a3c4c50daa051a262c53d0142131426482a7276a27fc2d288ef14e113262658147828e26ea262c1470042131449684c92a2e2ee2264c92d099e29ba262c147098a132c0109517097e24ba262c4cb028e028401185850b4613142db88190f22249c49b863b06ee2d32262c4c9098907d650581f51271131650481f5126d0dce1b9827f1cc90dce3358fdc85f34bf496781cc828f301c0a342ef8d1e07320a3c2ef004202841b9838702e20fc496083a307820d4c3898147098a135417c93d089ab29c462883770c824c9a262c0a105de00841b983f102e20e1c96083c107460d4c38981470046291c16aca4105f24cc20a3c023028e282c1bb8898828f2ad45588aad05aa1bcc4298791028d0dce17784d5098a0dcc3f6882c86e70bbc26a84c506e6027c0b286f527a2214c3e782ff879208541bb93b705fe04dc17193ca89ab0bbc0118a47079a29044ac8a36898b2a245c68a5685df00841e982ef28664b041ae8373857a28945c68a2e86bb0af40e442ef85de0b4c0108023150e1bdc5c58a55070e29bc325821506ee19047dd930d208d0bbe011899482c70f2410a816285ab4cc455a416386ba521a010c02113b505760b182ee804300840ae81250b4a03241f081dd21ba)) (q (ReplayFast.packedGroup 6 0xa66049865b0afe15b424a40f783aa074407480070126196c1d3806b00c253ec3cd829918e616d407b80930cb6351c469429983a230341238c8c814f4fb427880090151001e2d18387077207441f980070566352c035925b248e18a4054802b1812011405382a70601001e1f983a7081a15d42d183870712074496192ef000e0a9c14c864b014e00bc9f5429983a2168c2ba83f3074e10341c392c325de001c15383890da2029c21485b2800f001c3688bac800f192c0038c9c814f029c0e082988aeb15442ba45b58ee64c922d9c7fd005e0a622bac5750ada16fa214c0610851169601580a907720e9c049865b05222f522d1c3f3074e101a278d3ed190a24ec47142c9a3b213c40f782c88b374c2c3a241098212377a2ccc3d12461165e3bc86970a923e8a2c4c37d0249161e10686848b0b180c30486dc8afb52d490645638d921b0c36590ae8abb3eac1238df08a2306d4288455588ca1552103c3f70e36081a001c00328ed01de00180768147000c051455b800623da003c003000d15560018bf28a93000c5d2421b8006086a28fc0031a7d142e001896c89f3000c55244f1800625ca26fc0031689136e0018b6e89af000c5b144d580062de2269c003170d131e0018a06897f000c55e44b980062aca259c003158d12b60018b7e894f000c577448f80062d4a23ec00312cd10fe00189ce884b000c5ad441f80062d22207c00316bd0fb6001899a878b000c57c43bd800628721cfc00314d90d7e0018a7686bb000c542434f800624d21a0c00309a50cb60018a7e85af000c5ba42c98006247215bc003130509f60018b1e84db000c56a426b80062d62132cf071dda090c7734231a07e090c7f94225898212d4539420194c607bc50441fb840224b40fd892e840307fc53384b714e507fe26184b114d107f604a811728e507ee26184ab126107de53281ef1415065e32d867d0126065a0fac7170c76271a0f8c00b001208a407841eb841e0ada0dfc73f0e820172052c3a1014906ae0018a528313000c546417b80062a2a0b6cd690e8905760018a3082af000c5188a53151a10545214149952e09ec13f8e60824b000c530409f82ba027a08cca6b054e43f2087d1390ade35a2080c0031485035e1528c9901060482068d1650fc503060d38122816f2d1c4b281f3016302c455886f3156902c637a8c60814302846458c7b208e1ca485b40a18dde06ac63d909f0e5e4122044c34f059211c4232906280ab043c07f8dac80a31b4c61e404d9e723b2c0ec8f92804f000c11840238006257c4a2876b12f50086385867d287d005e0019436801f2e0c001c00f000607f427881f7130e2fd400f898b00a211f415f89890596267405c868317fe047c44580d906dd000e00184f113b6008400b801f001e008c0f880d68047005c010801f0eca003a00bc02107e6003c2d984df03a2005c2e5802304d244649b48cc318c6034200bc00f09be0bd400b89c08043003c01081f1004e015402680b080ab015404493d30fda2892044c7ed27a2213486b922918290156007802109f2003c0f889df27a1009e007802105ae137c00bc00f03f61d0c9e980168043262c2c284be802f05b44934003801e000c07981fb002e267c5328c7103e9005e0018017001e16cc010841128ca1d7a010c0170042009c029c76f00a9009e5f88002802f30c4001c00f002e24e4532800309aa01449e9853f00a6291a00bc017004e545c3b7814908fa243c0108055959e0492013c017001e16cc495800308fa240ca9d867f00a24f4c2d88a3914922e2c0df805502aa0e840f34017802e009a029c1ff14ad005e58d9515002e5454001847d0a3e008c1e991c7071e014c270847c80a7003c00183bd00a609b200bc0170112013405080b714a9028600b8089009a0b5c0508a25016f07fc29f40a1816e14fc0aa82c3014102de0f5847c8113005c00182d7001e0ef42ae80890f1e21843c880b703e227ec1af800f0e2e152439c863b054d02de001800f09720ef2044d1ab001d005e9e9800f00060b5c23e83bd002e0b4c26b405383e21d5200bc3f107a602e43459105080e005ca90840f04d64b8c5fb811880a3040416b400f80a213c40074051811203040288053003e27e2029c05101820624044847d147e05ec52387030006263444780b71472078c50783cd07de073c2d1854915da32ac4778c2519be501402988150d461a8438a8157094e199c40387c90ac5078e05c8798816f01440bd80b6831301444ca417b80a20224001898d08fa030428f8a0f03122914a8b8a3906fe0f1451f843f02f61f8c1968a3711ca27e20c4c051098d02de3818189148d0226028875080e7196c212405180a22fd42a48003016d0146039805117ea0304044841f003e0fb2044c47d01820224a8b801f0ea9022620f80c101120b941af820107f603840f181550e010806060847d0a3e27d44fe83c902f5022652784b3149501ce0288bf500e6022443a857d14ad02261f785a5000603044c78089133e16dc8c69405079620541ae8699019209f44c88265264501ce5fa847d00a20d04039951710ea0e7a039cbf50682014403987e31796276a039d0dd065a0804527405197ea01441128072884b02e489f441f8006030400f898680e7168c23e8003018201cc27083ed8afa282a112cbf500a2168c00180730b0e) (q (ReplayFast.packedGroup 6 0x1ec5b082150cca31ac1ac84a51e3d0aae1fb834302fe05dc15886e704de2ccc54f41e3a1aa0aac1568101098e1bd441987b70f9a43849a591a322720d7432d8d6903c6132c17f807a855b017c1c390d526a2037c30a42aba1aa08b608084c707961bd441987b702fe199a02fd0d507ee0aac25d822d0122471c88c83a307820e941e9835300be4c8c0aa80c900f60ab432f8101098e20cc37a87b70ccf438489c934b0e8e35a41ae865b02ee132a32fc77305a6291450488330f6e43849a59209150d0ab60c48773055a2a3a31dc2d315310ab61a882ad05a62a721a8c2d316150ab67d690e684bf197c128825f1fc10aae1558619238e0fdc1d18351055a18ea32fd04504aa3ef231dc121023e00e41fb92f306a518661fb937485570aac945450387ee101419c83450a0632241ac44e989d23fb42528ea88c2b0fdc4e244c389860e7a2dbc5b70d761afc85946138c26115c22690728c27417c231908c8bf71a5c0a6812712ca3bda2f9c7790a924e7214fcff7053e41422f6c6b9002d17a603b818888eb05341c98ef48487090c6d48eaf04823a8a121c4751b4a090c6d1447584b611d2127c24f201609047e8424f84b6093c7d345e78bc6115c71645e38bc211b422a8e248bc311c423786a88bb7080413284af0317062c5004265940607bc52e42318ace4b620cecc3b04ca06740cd82311f71099613281a91dc9173e18f82e90721140628092708b97482421c45c1a4264412150c5c108c624220d0c1a1090611fc73441a1a05a1204737418b83de296a0c3c9530542062c0c381a11e2d062e6ed818b1b7d17062e08465089a38922e0ce1908b241622dbd0bf0d8e42d22d9c8c12489168e1a389d08ad315a4951457f8ad24a42278c85d26d9100620081ef14c619e452a815b02f616b4904886709e110060f78a6303da24dc200877121aa295454785ab24124d245434547950e1bcc54744f1950e2a3c07bc54501ed12f65228139150d125638980a0885316b42a8887e88331f8c26e854d18dd100603b877487d71dd42204365a86a1aca180c36514950b7e2e291f10b7d0b2e220854683eb011409140f786da13c203dc301077a01ec07b89f50b5e0b2c509887f14420f2c10b815503ea262437a93d314220fa438b89050cc61d9ca4787d2859703dc4fa83bd05960b7c98c811a85bf0b2c50f82df12450b2e1f181f5131201ec18083bd01ee27d42d7888326d6288450b858f227221643c9840903f24f4c4918a112632105450641f580f60c041de80f713ea16bc3f48a11286a28340fa8a2126d6285c2c7841483eb03dc4fa8c71142650d450683bd00f616bc44182ca80f70ef41f584291436100418080f713ea0ef409c807b143e1dcc3b68a1314420dc420c857e80f70c042148a1b0272100429d80f713ea0ef49e98a11142a0fa41b081f5092a28345099319078601ec4914429a4120ef2200c3bd262e0c0417a80f713ea0ef450d93d30aa228444c4814d0e2e1bdc09c8f1328ce3c421f5c55113110c061f584011442286450983bd01ee27d4180892326322834914885f21c23014214430186022862200ca1908020ef407b89f50eda287c2d19319097a248a2d1ca0d08020fac50983bd0eda0b2e1658a1e8aff4f4c50845758de61634a8d4401943215fc51083bd01ee27d42008923263228341f58a130b5e48a442f90e1180a15d22bfc0f713ea0ef42d785950b8510061f58a13141e0ef407b89f50b5e28642d3840103f226243f48c5d1422286c1b38717272a217c43090e10f223014510859507ae1d742e086ef16cd100650c85a707d6284c1f180f713ea0ef42bf8a21297a23a450887e913120dfc20090fd0fc6286c86b93950e261534592457f943212f450f8a0f130a12c450b4575943616442e143eb941e03dc4fa83bd0b5e31c44c48a150aea286c98b854d0ee60faa2bac0f713ea4f4c5088c7113120fd424a844089e31c5c1f486f313aa410c3ca883c892b0ef43b88a212692169c50c40f7877a03dc214d209143503de1de84950852287c3b68a2101ee284c1dc898915ea3014508884d02e2435c2a8936d18a21c4c42e4495877a0ee49c2898887730ee450980f7143e10a62148a1487d7152c1f54429896a28621f5ca1f142a18ec1de887f26d628843498a170cc242648538a190d360fac85143b98fb607bc1bf83e1077a10a41dc854d0eda286c87e8a208853125450d80f7142607bc1f083bd06fe10a4a5e8951080110a60c183bd0eda10a224ac0f7142607bc1f083bd0b5a0dfc87e8883144110a64c483b981ee284c0f783e1077a16b498b91fd1436156451040f7877a1dcc98b80f6860312dc50a40f781ee262450a83011442545c50b84ab14310c0650d83bd0ee628542a08301071220ea180ca1b0de61d0c1de86970aa242aa07bc3bd0ee6060c1808a210b5603da180c3bd0b5a47f207bca1b13121d0c379934901ed0a662d68773102503de5088679141e053434b93b081770b4c0bd406ba2ce17ca003c00703a60e9c0e883f300d60a9406f87ad0056101c02085ef014602a43e883830686029a054cbb1188a2ed40c38c6680d70e9c1f984070126196c00383b903a60e9c1f980f711d644a414880bb09fa02a4327806900d6029c18780930cb6074414c91b706021b743b98c0d0bb10c06a0a85d9012607445d886c511c1) (ReplayFast.packedGroup 6 0x60c0bd81d704c617a41378c0d004616ac0e4850b08fa156c3dc41c9a866008ca8b82a90f3a1c5c0e4876b04d50aa626d84b105ad008ea1981d70436156c011426f89aa17a415b81ed043609ba131c26300ee29940f7887509a909be3ce840e84c70aa413184d70306075c164850b0436137c1b88b4a84c7075c0c1826304de0b2415484d70a16147c10d84df08121f8c86e8cc705ad0aa60c181d7059221d2137c0770ef2098e0bd876f0311097e225845e84b7096c181420987660aa20d0c12301aa020c00183f30412076c0d0420981060fcc1d983a504de101c42384e50a2106862a885ad010a082406d8231173214c206ac26302460ab404681e30246098c15680a307e64f0c05487730d26000c01f803d0c960e3c41b825f281203542b18375034229e2156c00307e626c41d28c5684c7048c05481e30ee60fcc9e193af023e037c051869326324c44046803f055a098c03d42ad94f210ac2008a0884c7242c11282a6815309a400183f3006602a49d7826305570aac96b426383c600cc05493af07e6000c13487730a3a44641e892090242001c5e083bf0dd6098c15681c506921fda156cc2b1d0a4b1c147426381b609a42dc85bb0246160405c86550ae611ea054c3f3000609a40f187730a3a446490493c3071e432c114826302960a9405c864f25ae5044051927f0152330a155c085022e1f5a144d40f0d2909c60418510845b178c2f085e71c4506a61b9890b0352052210ac90b00f5078e04883f3029e17140e0812108824da4264800303c634b4314867683c70fcc220822c83b745ac8b6414f800604e61f982ca813f1bd4039c6f71511000e1f98073000644640a7813927864354264883b24121a5c04f40ad8dea1bdc5d3409f80f6151c2fb400380e6000c1f98345013e0f4443991310dce449400380ac813f01ec04f838700e6053c86a81e30272027c37a835b00e6000c38987730b8a14ec0ed85830511027e09c90d500e6053c2648003068e0e1c1f993c3042a09c45478773013e3d4c791814d030a3ba2144d3ad00e509c61c3807307e64f0c051829913e5053e03983f32786000c35c814f0512164c1568345067a09c400382ab0d2a0b4c51042ad80e6053c09c83f32786000c389911906a2446c430879105a60aec37b920916190a26144814f070e028c1ad83f300e64f0c98c80030e2618f45058c5110c21e4439c854b14e10aae1f9862b224a449c9d081bf080a19b2138c2b104e20ad20a7c6b900060fcc0a783d104d2446430c83450d4e0acc89280ac829f04e41bb807300061c4c98c8139029e314488d863a829f1bd4430879126b504e686a8139148a053c144d11902e70b4c03d414fa1aa04e4522863d00061c4c039931913f23144430879106b60e1c39c898d0a9628ea09cc07307e64f0c98c80030e2643542da83c1148e27e416a809fa41201ce86a810100e6131c2f4809f00061c4c62888610f221bd439b873508da0e7a039c13900060fcc039945d10f60d3457241398176065c2f440bb817601ea04fc35b223217a4001871321aa04e422183770972129c628885f21c24f9c9d18425013e123a09cd0d500bf0ddc1c0843e8007017c03b80030311017e1f993c30006017c54783f32786000c3b98a83274229c4255914e80bf017c001838721aa05cc90483f327861ae43258697148e0fcc9e1863d26322a2409c86f7054e3e5209cc3f3278618f41ad8a89169a04e437b883f1e1214140a792690512119471c417387e64f0c4f284b513d903862ca807680e70384039833b02e621c2116c68d25f21fc411e87ee832f1d0ca3d407387ee038494d834315c9000e02f838706b643540019319032e1dcc0f1822d055601cc1568acb28422812039c85f10c243843c882ff00f60c1c37a8cc92696468c0398a74860f290431e85450de61cea17fc41d27ce2902156c3ef224628fc53e83cb28410aae98c89990c2e261c998884d2352265a116d2090005078e9048a450dea267461a8a870a8a4cc44298791098a29ba0cbc00300be0e1c1ad90d507ee4da4206807b0782078c2648197148a2634a1093171481078e1fb8003081a0e941e0936900f64c6486a81e313f208b451e8593274108b61fb86690b1e230c34c82b30db61b641178ae283c743540019369099201ec0cbc2150e861bd47f793170d2d064648c920c8007017c1c3835b21aa0fdc0cb83ed0202078ca37807b042a10341d28003060e13847a984c703223c8c1a194630459000e1fb840d074a0cb42d3861921aa0404a37807b042a1bd41e5838706b60d7c6b4866927461d34426839b21ba435c3b4869911ca13a426380c90006077a0f1c19701764da403d41978e864ee40bd805f03c6055415682ab02aa21ec2028743070e0d6c86a83f70202131c37a8359000e036c001807b04d2065c4088897077d000e1f681010dea05543a1819117f6000c3db87cd21c20bfc8d191390cb6132c6b441918dea06140c885f90f961f343e790d7107e214c874873b23461a641844359a1aa04041c383ed074601ec5b082151d4e3a340c281911d164bfc75042ab82aa0ab402f887b21aa032430a8101098e076419683a300f62d8410a8503094a3d32001c14d0d2e000c76f41e391ca078c064805f21aa040419682ab055a0d641d1c6a70fd50d6602f80c90c2a0ce420290d507ee))))) (q (q (q (ReplayFast.packedGroup 6 0x4df2147c2a901ca07748b886d30066038c2d7859323a60a3c1fd883111160dba147c28907f6079c00f81d103d214640228d97051d077607283fb03ba4bbc0ed86d70b620e9433f81e7080e148c9b587788543052403d41dd83ba197214fc38106fa2212147c42f20420cdc0a4892285134d847058459204d054e1eb876d02a501fe03f80f6845b08b407b42198b0a10e2104c2a101ed05a622e80f681330d3c04c87430bda008a04cc099069e086c86a85d081330f5c39e821905120e141fc8cd7279205a404c94b9041203aa144c74300a2008a10cc34f043654f4052838905820862138c2c1014909b61a7821b053650d4a9e83890431096e21180f68467026c5b54219a84a05720eec47108b240da0dec15d057e01ea0d1c54b01ed05b634186dc82af501c4a6411982ae42e408c90c882af055c38f872b2159055e85d87212141046639290aa81ef0e7c07b8a7102321db4537877105b6296208cc39f01ee29c42ca93a081ef046452c839f01ee0a9c4ff81570a9a29ac2c681a3149605b489c8a3b119e0c5c51441ada042541a0d1c39f02ae15444c980f713fe0a9c43a416d81ee0a9c1cf81570aa2264c4ff88751496153453586f30a76046452c885321c205b43d887cf0f2223641ad8a3b0ea61cec1e5825b035905b608c8a5901ee0a9c1cf81570aa2264c4ff887514960fc42a68a6b109a43848c588d905c628ec1bc87c282af046452c839f02ae0e7c2d6936b271a299a0abc8b114dd03de08c8a59073e4f4c5258c7113264dfc08c8a59073e085c0aa80f68233046416c892c8233055c525839f27a627fc15385ad02da264c1f1874321e60dfc9f88419023105b61f1815714960e7c3f4920906fa04620abc39f02ae0a9c98c8a2902da264c4568a6b0e2e0d9c2c68575082a14ec3c68a3a82db0c8c180874321e60e7c38b904326fd055e1cf874321e61f9c4ff93191452055c4c9928d0fc6435c9148a6882af0f741cf88ad10fa29aa09dc1ef1241039e2a28970819715144ba40c1824254f4a73834e814f478c68d40a581e60ef40108c0c806b0f44a2a84e70bfe0a22010cc71014a131c010803502020ddc06583d102f61dbc96081890356084c62885ab0dea0f2c42f94a10f9a05740739486814b0084028c5ed069d00d601093af069e0b1c0ae40218042445c01a808300a202945c881a680a300d40418021222e0eac1c483d100a202bc145813a80a3032c02886d30d9e19f4338865b0042445c1d6803507a24d3462c95190d72008c9d7808304660f6c1d883af07564ae41c48077051e047c078809b02ae05140de8315014e217c0d180c0814f4384053816c834712546284157819235a418d86ef0e8a213486e90d7018216ac0ef815502ae071c190854f2969055e18d81570dc6153c19341578c6e017417686e50b3a16042cf81dd054e084c30940c184da48a427c403580ee032c3ba802107124ebc95c80c1006a343a060c021222e0eb41e895190d72008c95c93af0712032c36986d1014a0a440908035015e241c0e18145062a06ac1b5815d053e029e379835c8043546403b83d10042471c02886b90ade008c6b4815680a301dc3ba80ca806b048c09080af17dd008603b80cb0eea00cc065840304e209a41e880c1014e0a3c05a9519052219f4632916b00ee325c01086cf22624bec32d80930c9e01441dd829b0d72008c2b78d6906b603cc13983fd18560efc09781c50a760aec2d582d50d720b843e387c50f7e46bc0d1803504a63c747e88fe708b2320201acdbd1c7200d46f841a384aa09840d18dc11bda128432640c184d2546415540a7800209c406584032a32029c9e6800104d20f449918d4b000e174c1df82190445029e13882690776546435c80230ade35a4065840306b60f443738695014e037c34c83bf018204bc61581c50a760aec2d582d587de1da442f90e12272040215dc26d097212fc2d386f5222909c6a8c86b9004615bc6b4807702ad09ae42384e504e1032e1e8932502ba0f4420581ab01220e24a38810116ca131a061c1ab069e086c0618589002e0aec35c802301961bd420f941b04d5032e061834f002e1ae401187430ef20b5410d80cb0ef2165c7d185b102d6497490b42d58b120d3c10d8b4a8187032c1a7821b0202084c1f48361018631c419683ed0b4e1d9c86b86630dea20f40118361118a0e7a061c21b02020f2c01182d510c21f5406182cd02b90b56410832c8187086c08083c900f60f2c01186b905ca0fa41098331044e030c34a40cb869e086c26381ab0202084c1f789e705ca0d846288c91024a218406587d502ba0cc41f99387044e0f24959807a85a70f3c2f240ad815a291211ad1710a6107260c1953b0392040409284c7046a0b26167807a846b04941bd8c9304360d3c03b8189078e0b140ae866f05f606aa0e4c125098e060ca9d805303920bd4092837b00ee06243ab8f6f059e35a43bf856f0771072617a823480a70b641a7402380460fb40c481c902f60adc02982ad03910aee08083c302490ade168807a84271c5c0d541a39fce09846fb40e784d20fcc1e88213052245d42cc81a3290222e4475940b03fa039c1df8bdb11d907260e48188804706240e48023055b0b6409242a98b621732137c5b101ba4a0a011c0230311098e10d834e804705ec0119465098d072603b834e8047) (ReplayFast.packedGroup 6 0x8148fb8ca7046603ea1cfc33d07e6482416ec00f067a4f0c88b82dd015a1dcc03e8de487370b74056433b84260ccc8ef9388855b0ab42a8833a85a30b441de41f394c607cc5044399857e38a21bac0f31b2e4794a7342ad8aa20ab2185d1011c910b061ba8a5a84b3280c0f98a5c82af0afc748402784b2009ca1a80f30582055c41c42c7858e0bd416a9072858f427c16b906a85830b64a1a82c7144d096612c8551004d09661cc82c1004e1fa42d7943501e64dac185877312920e2c1ea93bb02d64efc1d68259280e510a185c0270616159c4d24399804e154489e438d9ce63a043988e828467164426e9365046616021c0c2dd058e0b4457342c1a86a0b1c16e8a32804f50d41608021004d0b06a1a807b058205720f4c095239a07a4075437b86d624a21bcc5ad22f5085e07680eb00d2085a114cf7502ca3e2206bc22901ad0dd650081f3125d0cc6198837486ef38e4176908a86eb01fc71b436f98ee4ab4465914a86b30594707435184221ce21a4c3cd00f50d1e242832c839307241f6432b8c06495a193c87918090bae31e893685070a0c7c08f8905aa3dd2164c2ff055e3dca141c28305ea0c6c7b842839efe0b5c7b9427d8ace217498787a484d729f487e8a8284572e740f982ea8417297c50281f3126506f60de81c1860e28120dec307126607cc52f41b5836a07cc1958a64836b24cc37989388323064417082bf20d10646843816520b9036e2c88282810b41c40b2909c801f07040da800f009f16b4118822b03f1003e007838700a601dc042800f070e0e140da81c10376013c3bc93d3042201dc06d81911f323cec26381d9043a0a947664191832209f206dc5f3060e0d72041d00b047a3f42007c33d069e003c1c48021259e01dc04181b5038206ec10581bd04d6036c48c82c922da0c9a164c91923ea112c29a426b8d2e15244508aa2837b4b3c03b819104fa1524148826b037909f628784dd24de4a9a135d2cf00ee1a5c2a481651fbe08f480a41bd9f9608f480240db89ba14342b28c40815f400411e8fc6801f0e2c5c8833d069e0214041800f015e0872007c2c907160cf41a781bd00ee020c04281b5038229941e2820b001e036c3c1826a801f135c00f84b307ce0ad400786990b521da442f90e127ce4e8c26984ad027e26aa0dec1bd078a0af413e433d86760ab2029c05302490cee168833a818703cc061433b804201ea07bc46901ed0cc631f80f6864711ac07b431b88ce03da03ec07d01ed0c5e25b80f6862b12d407b4309895603da183c54101ed0c0e26680f68603119407b42ff88c603da17dc46f01ed0bd622d80f685db116407b42e388ae03da170c45501ed0b5e22880f685ab113c07b42bf889a03da15dc47301ed0ae623880f6855f11b407b42118c8203da043c54f010d07e62a884f0827707e409d40a5814a0842016c02d0aa90aae0c18426836706cc28042a9a3fa01da153d37300ed054e0a980988523180c427428f8136104a144c3f70c1506fe0df87ae82cb118407b41118a8603da07ec1111bba03f474a4111822246fa043c4dd183648540b28086802f005c1a7428180d20ae2131c34f04c6445c2e3427f84d20f441f983be844b130c1af421d82ba07c6162812483c31b5c2b18936832b3ca481f81951c2103fe07f94e68387082497786da829b0dfc4b74135a3a204ec4954131854a0ad2097c1cd0332028a096c1a71182047a006c00d002a0232057c1a7054a047a008c011015e089407b40af815e004600880770732170429b40e18136047a057c07726a629e403b935301ee12ac54040118502004403b935304fd00460088120815718d43148208802301dc0708cbf26da004405780df01b601dc05482810a6e009410e80ab071a20140e18523016b0a2407b40ab815e037c06d8025025a1a9c1ec8269050214dc070873d0df61e0c15780ab015e02d406d8269050214dc03b935307b217542ee8675093e0a4432c81350c8a09e2008c12d016a02bc06f86a701b609a400f82810a6e01dc07083d90e7a04bc0a681f10f06009400894f10b0211ec329849f026a0a42097c07701c24db2096c5ad00ed02d62a68076815f01dc2a680ae8033006407b40af816a02bc09140b5816a03c4036828100ee4d4c3258208816b0a0429b807701c20f6439e81d1116616bc06c80dd0246170c0d380b50fe604c409783ab03c204b43b086750155070e0e180a3100a1a42096c0e107b21cf43a782910c1e04d42c0919d025a1c3c18881c301460a7c34841358aee11ec09a8315209d04be0e8807715c204bc45f4131875a328c09842818502048c07083d90172202a140d20900ed022604480f684ff03dc3258088829f130407b40198032053a13cc5230411026603b809884db03842ca809884371824427414f9bae11647b840e5a5020a02071c773029d017e07b83fb00be038c2c98c2901ca0e420eec07b03ba398c13d8e7a83bb09e413f8fd281cb16bc90891d281c7007c1a7805f01ca31c4071838e81cb0fec02f80e527760e32072c01f069e086c136841081c7045410d405f81c60fec9dd829f11ea509402f40e381c6007c1fd93bb011d038e15480e5051e038c14492ef22e2077436d40e3803e0d3c6cb80e307f601141b7428f8b5e164c2e182a901ca1ae400f81dd22e20a24147834f0046365c3a187792232)) (q (ReplayFast.packedGroup 6 0x164413682e90ada15942b3827d24da05dc297802127c60d2c38d871910d6507c0df941c80ef42c430e812280bf07bc1e3861b1409014e00b855102e20e1413e81ca80a30b2411440218aca159c010402380463dd415f8f8080470bfc1718f7080434754297401780a6017c00b8125004201ec011821d070a0bdc1be80a68047005c028953b00460d6c0e4405380a604040288017024a01e41f6953b06e2008e02f8051098e0cb401180770312008403d8017024a134442b80d102b901e608080230132057419680770312008403d922900f2217a04cc05f02e20cb402884c70b52005c09283e1004601dc0c4802100f609a41fb81630c3235a435387792272213486b876918a21a643898b7105660584178822f06a6097c36c828d024501e6870810e80bf005c10e805300be005c092802300ee06241e381ab065a014426385a90dbe0fb4010807b02c635a457a944506ba040409f80d680a7005c029812480bf005c0928053004601dc0c4802100f6005c09283c703560cb402884c70b521b7c1f6836702aa0bcc6b4821100be0324069815d04d2504410983a1263e2bd4a228c5910be21841ae810121c21e440a287490e721bbca2f405f802e06ac1968051098e16a409283e101fe077a029c2db02f50146011801f02ba005c0f84023802e014a010c017059e049200bc01703560dac02884c70046057400b81ab065a169c109931d10c21f5402f802107da0da40aa853e80bf008c07d815c80a3005c0d5805105ca040404c8189072e16ac0eb931d10be4384998835d00be0be41f6802111b9017e00b81ab004605742d5931d10c21f5410988a480a3075c011815d00f201440c4807704e20d3a028c5ab039e075c00b81ab004605741f28213263a217c43087d506660be41f6802100f60d24133402380460144052884d21ae005c0d5931f0659014601183f3002e06ac1ca839707820d24203802106b60fb402884c705f20cea028c023079604041f98743002e017c1f54023802e008c0c4807700a10296052807b22320d6c01083ed002e06ac05d821307d2017c26382f9271216ac43088650faa1eec19a81df044e25da02fc01f00be044a05dc0a5032e01ea052c74307e602940bd841d07d60402052c0a5098e007c1a78225002e017a052c3f3002e06ac0e780a507da445c08082e506c21bd489c91a30aae4e243ef885f04ee5132052c01703560db4109938910c21e440d1835080f3005c0d58079069e02ec0ae801f098e029408093af10ea0fb2052c017035601e41a780bb02ba007c26383f300ee06240528349270d02ee07d80a580f20d3c00b81ab00420fb41b680a5003e0cb40ae8213263e14fc43081550be9029600b81ab00420fb443a84c680f3030c00bc07901de01dc00b4079a7a6062403c80a502ba000c00b40a5814a4f4c0c48079059a05ea052c0a500f64f4c0c4807904c502969e9818900f205ec052835f095e0cb2052c0a507a24f4c05d818900f205ec37a834f04e6068c5794273907e438437a80b90536468c4dc865b0cc20a5405c835e84c70b0c0bd40bb87da06249e98079004202ea052d0d5020101e603c800302ba029407dc2bd00f5029603c800302ba4354080856f1ad244e41a3884c80f3131c1f8834f04c6040407d8273004202941f6807905120574268832c85130f441f8840700424acc1348b0f05120d1419c8d690c8e2ed419f40fb85a20d3a02ac05501f50be60d5815b098d0bbe4cb831513390b7673b82d51cf90a3e1d0924c840b12842518eb8822708941a7402d82261b24016414787ee09a44d8411594be096c52d4007840a051c0038391022a27c213fc5f129b108ce7b182ed1ba90816003829e828f03cc0478007828e001c01380f30615051e0038d9682570c6c6eb40ff8f76219498f4007804e03cc07f8b0101e603fc01394ab01fe03cc15692d505de03fc01380f3055a4b548e6806d01da001c8fc8269045a01a4325838b0d06051a07fc2ad01e603fc00780390116040c032812b1d5a091475b412b80ce01941708eab048a3ad2082c1051d7e3b1416b8ec8820b041475e831b1d8d041616a82f51d8103fe07f8113022a3682003c115000d00d60078039073900c6a5a80a0800f001c19e82ad025600c41028429046600d41259427020900d619e8429004e03cc1c4800f0d2e0e6c01a4205867a04ac0188007055a009c079883b0ee60e2400780ed06ea369c9a993170d2e1c8407d412b800e0cf45cd812b1076003c629929f0bb104ae003833d055a314c820842924124534095880f0712100c1cd8fa282570e041e8802701e6445c203839b001e00d607680fa800f0cf415683f3222e4f0c003883b080e0e941d383a9006a16442d684dd0b0204ac629904123ee203a095c4dd0b5a206c043853324b60a3ca084105a2123dac3948f8c806b0cf41f993c3222e1a5c003911910760ab41cd8f6b05f209447a74007867a0fcc88b82ad001e04141e8826910e600d42d6857b0466001c0e282030bb1001e1e8826907e615ec0d894b10a66502c0958205000e09fa119d2090679041619e92090466003c19e83f32786445c34b82dd055a009c0798de101f6041491091cd1cb508ce007833d07e64f0c88b80f3073e08cc34b8de101f60414a2d8e5a846706c4007833d07e64f0c88b82ad027a050c2d6832518a6) (q (ReplayFast.packedGroup 6 0xa24146808905031b4c61788de836b01248bb41ab836a06ac10541a18a7e068414241bf837e0a021bcc2e9006106fe17081be860f3dcc15f8f7e81671ad4050408181661722018c081060e0a8c146833f001e272c3188030860f49b4040427ba132059483741dd84ee272a040c1dd04f60ce4007833f054601dc2b6828d048a0a041838080850340d415f9028810301dc15e824507fe02045324245848a415c1719062848b0afc17f9082810321240408251048a0a0437682bf20110a0615f8fce8103415c83384a117021bcc128824503223f147ff94b501010776170828083330a4c0ee40178332005a04dc09b002d0496092801686eb452400b4373aa4a005a1b7c36f002d0dc63d2801681b7036c00b436da55e005a1b4c379002d038e071801685330a6400b404f809e005a1b3d2ad002d02a6054801686c34dcc00b40d581aa005a0d0c1a1002d078e0f1801683f307e400b435fa742005a1aec429002d0d4e2d9801686a34a4c00b434f8b96005a1a5c569002d08c61188016869315fc00b4347a6ae005a19fc651002d0cf64338016867723d400b4339a6d6005a05fc0bf002d0cd6409801680af015c00b4333a1c6005a002c005002d0cbe6148016865b4d4c00b4325a62e005a185d1fb002d0c1e425801685f320ec00b42f7a412005a179d1d3002d0bc68a5801685d316b400b42e78b72005a172c54d002d0b7e2a9801685b7164400b42d18eda005a166c5af002d0b263b9801685871dc400b42bd8b8a005a15bc5c3002d0a8e2df8016853716f400b42958b76005a146c595002d0a262c980168503005c140827b26d6003c3288165002e01dc15783ff20b2212c1448309060e2df2144c307170103fe07f8a7906122e12140c01726d6003c170865100ee06fe0b29026829305240df427b802e09ec9b582811efe194403b82bf1ee50a0600b827b26d6005c328807704fb0b840b28f7084f749b400b936b0ca201dc0284277865e004461742738c4e486419082b484e3005c90485932296126c0fa939080d7005c2c9862300d509b600b85910a1109a63fb801684cf0adc48982cf122d098e00b85ad0c6618d429c4197832e2eba12fc6f30b3508d647c825d0f3d08be00492a4845353640fac03f03e908960369140843b182464341f383e624da10bc2fb02ca37ac11e8dfc818341a484382d7213900860109385002d008601080418aa2005a010c171008203040e5802104274db400b41ff85f60b840b28e1483e340dc14890268183005c0b8804e808305c4020800f1891014e36b86150d6d01060b8921900a60d541c3831910ba4f4c0fc81c50082022431380c0808301043bc877d27322aa2029c52705ce1c6c8b6817100a6030619081cb070e0302029c17126da48240e280532961077e17d81651c3d05ee0bd82fb055e2f420bdc17b1799010600b85ad0ca2005c2a885ad00824e4c34b40418082005a0ebc25b20d10106020936c839f082c1838188839338ac09f82b9211e07d4a6c41bf852601ea0d5c6f3128d06a61c981608333164c93d4197860607fc53c418986e601ea04dc593042e026c04a849c830f09ec58441818602377a057c0af057e0bb470d40afa0b60c047134083815e0afc04141018ba60404009916c82ff173c1c9417b857235520aac1551c260bb415c903d2482412a0bbcdd705fe37720b1cdbd05c636e20b0c16106020bfc708415d82ba37520b0ce0b057240aa0aec3011ec1055670983012065053e1808f2e829b0c047ba414b9c5e0bb4842413f827e0afc1768e20827f38ac180906082770c0471a412b8e9e4c12039c073148d04962d6925b04061e9208ad41f063a52d43244113822641741768e1e82270c041cc4111a4e204ba080c5d5085a11ea07fc315029e2dea07dc61d21621f940c181ff0246049a077c2b9214101e603c906d060238ca03cc16505f63882020c0170b26014c051804101f604042c880790b76023c07f80ee80f3005c2c980530146010407d81010b2201e48c484330f0e1874a6e860d0b46061a087cddd0256376a065c3a122fd01e600b859300a6028c02080fb0202014403c856704da005c2c8804101f60ff42e2859300a6028c08080510592159408781870a661fec3898d970eee1b4c21583e3197a05340658180821f005c2c8804101f60ff42c9805301460404028856502fe043c8b88020821f171405181990ff6031c6cb804705be1b4c0d4842b0526253a080d3d3027503ee020805301f64f4c86a91d1125503ee02080170b26014c05185910202435407d85bb021e45e43c390b10c3a0a8c0d18a5b0906395a087cf73022225c40ff8b7c81f7040407d80168203435400b85930b22045207fc3011bc903ee2c8859301df3df48c4861d1f320ae46f24041802e43549e9859300a6030c02040d7940a07bc52f40c3814a028a020c0c3002e164c2c8804100ee16ec068cf7d057e3e1a061c0410a464f4c02980d100ce023400580390186047a068c0410a4614849e985650ace048c0908281012a030e4e580bb840e03c2053cf7d05fe3e62020c0170b22164c03b8041002e164c02980a321aa4f4c052c18b06120992020c051002e164c02980a30b2215942b38079014a06640208129285e08d2052c0210133189c4e5404180f2005c2c98053014616440cc814b0082048a03cc053002e) (ReplayFast.packedGroup 6 0x6f408d800b00360d4c502818b03ee162c12d805f295a0c9a0dec02303de082432d809300c2019413782b501c2160428b84e30c6e144c54a411b8046082432d8093006603842c08b4109b2009401d803903de0dfc08d81bd04b6281400f82c5145d06f653a8a7b0422163412f411b823604bc53a84f514f5046e08d81851c95069e32d8093006603847f541a187221722097c1a1030a120409741a18902067679682e31e5d046e72782bf1ca1007608080110d9e1b4c028829502360674019865b0126008c00e8fea812f24f44ab896312ba0f842ac401da432025c00e82b51c9224920cec03300a20a5417380110da6196c049810102360674011806d22823faa0cec12b0045046e00886d302020144019829505ce0b2408d41359b8a0bfc6e5412d9c720bfc70f411b8306030443781e707f604ac8b182088203014417294c081ff0b8c17f82551f8500460cb812d00a20b9c14a80330202018c10480e116820b9402093e300a20104051829505ce00cc0708b4100c604b408080230412004408f81e50bb60b0c34981a70516019404182e305fe3cb40c28efc8023018c096805102020824030829505ce00cc0708b41026a009408b81a10082028c01185db01fe007c3bb8011023504d6031812d00a2040410480610082002c046412f9dfe0b8c77e40e1812e03848ca412d83ba065a095c1d110de079c03683fb24ea3faa028c12b00a20b241618c2f0c9604b42258088825b0144164864b025d0146096864b000e0144095808f011104be09580f4825b014409586d3026a03d421e80a5837e023a028c12b025e1b4c168813506f2028c07a806705ee08c44e59219261e493c174853300a202941bc817527a64f8c0968391007a0672097c12b04ee018c4e580f4825745cc304830d0d6204bc09a812b05861014613869282571ac409a94c105b60c2c118812a826b1b4c09a412fa6061ac409740f781ee043a09ac08905ee530207bcf8901ee3dd2080c1f510a102de3c288ed1bed018e369864a806303d407582e90462018c151833f134a0a3401882c903aa02da06dc0db045e45c206dc1350066137417482db02f616040808437050e002406d4135a31210cc30e84350ba62abc1164105862e0c2449740f5842e0912075c1ff006b00d470b82bf1c45030609a8c0280c709f4183403585da0c0482b4031837e0ba40208031004208ac0318c71001e013c0d7843d0c96440401a82830182041410882dd01ea0dea027c041009d0306060903f05aa40aa060c43d05ae07f2031c64b05d20104018822b004206fc21e8283001e03ac1b281f3037a18f481f8215035e018c06091e7058e082ca049101156e40440828329019a24a210acc3f06e103ae115800f037e10f4020828305d200c410a823f286a4efca5180ea847f10f40de820b2202084484d84a90209082e12c89308183082c0f981bd0c7a030478384ed20c508ee1748b990a5606ea115c61d03e30a2410941d98b1a1d120e0c835126d02de160820b04b61a5c0de80b720d106fe1088041069207c4003836704620bdc00782e9006206fc0e08f7520c626940cb82f90379070602081c105d200c4975926d00820ba411881f1001e14bc29890271f860d3411f8ffc837f01040e0834903e2001c1b3823105d20bdc007803100424f1c4d281bf24da09ec028819708fe0be416041bf84620ba429781bf24ca08aa0e0c1f105ee003c02080632946019c03293bf004208ec10e8283020a3ccc84181d9038108ee11d8249063609347fe4249849a402211dd027063640d2115d05921063c0c275836b14a107c617b803f03e218441a741f185d2010401888af052207c47e88fcf067230dc3958fd683e30ba40208031115e1084007822b206a07c419c8c370e5640ea115c29105d2010401888af007e08ac0458065047e402a115c73105d2010401888af0522420c19c8c370e5a421a10fc6cb0d9242620c4c2930311087629a862505d20f7a10bc2af05c2059482c42158016004c04541fda0520bd481341d583aa189c0fe864884070a4c10a41fd83aa010417481fd001e019ca0f8031278d07f60ea80210082180c92d860503bf085c6f741d583aa0104174823124ca14ba0ebc603069d0756020817104620dc206dc2db01b605ec0058bc4838f0c5418b893683770a240ea9106810b021415782ff20d106d626e82e904da080c12b419183220c041ac41919c160bec81440bf8d2e2d1c0134037a00e091c710402783be38c41809068800f010415e8213051a0a24140821305ee001c0da828900820af411882e9011200c40dd81af03f214c4917863100ce02fc01b81e5047607f4013892f0322071c24091e91cda1cac73541c7838e3fc4124902a838f1cbc396906283230e34240907120d21cc481840bf808208c41748007035e14c40fc86310376084c144828d05f2008462993010e3900de1748041011200c41098289017e00dc40740bf85d20104044803104260a2414682f7125e203c10581ab037a075a01bc22b0581001e1098289051a010415e82810322010415e82f7050a003c05f821f04260a241748031051a48bc01b82c90496082c0038921125624e457a892883230a140078041038e084c14482f7043a0a3415e828106fa06fc122872f03210df629680a0850b0a1417b917904250a1602082bd0426)))) (q (q (ReplayFast.packedGroup 6 0x388415c907481f705840c9818f02ed03a617f8f3a813f027c0ce40298052371a05fc2ed05723cca041c0831e69027e17f82bf1e6502160198fea80bb0b94044402588ee11e402e8449004901be04f8a410de6291a01ac14b05da0ae481b402985c6372a00fc085003e49dc172803500d2148c0d9806f02fa010481080bf0052049c16980c101d100a60be85230082408418180fd05a612f407d82c90dba0a245f184890052486a05fd021017e0c0c4ce80fd05921b749c8830d295623fa07ed1d101d347fc1a1890c817f049c10882d301823772042c04100d20592037c16300de0bb47814017802e52ac21a4017a95647340749391002d01be15c8162806b007c93b852301621464291804105d200cc01a8069003e49dc1729021010a10d435a9391087206ec1db806f03660c7405f82f9021e43fc10880fc821f01a400f927705ca408419e810f03660c72037c1b9059244940374085852a148c0208033006a01a400f927705ca408490581d1243604dc04281b9065e365c1498173126d021602482e9010a02fc19e82f91b2e043a09bc4892981043e34b896505d60dda05fc29f017e08cc0858126810b0744024902129ba0c74401843109123074042829f0541021619e83f5079e534a037cd9703c100d6034801f05ca00d402290b11152122c01982e508724084020921b076a0e9c49f815f063e01bc1c78ae880d3007c93b82e50246011421c85192162148c090803300d2057c24882e7010903562f790b0810b0c3402282190109007e13c8181036e0d5c8e1803d0306028c06a801f0a46032409b802281ab06dc0c18357030200e429180d523860324006936706ae00f408740d5801603544da4183836e0d5c01c800b001a06040c19367030e000c4da4187836e060c006936723860d5c291803d0192043e0118187021e0d0c02f418787fe066c4c84183836e148c0c1833b27a604720c1c1b706ae148c0c08023003e470c064803d05de04de0cd8137021d06068c78278829f053c5e982ff178d053e15c83011a4d04d609a82b9029d053615c814c82cb01fc03e890e82b337741718dd882ab0e4414f8154816302c40ac82ed1c75056617180b0829738341718e10827741841719074826f307c02f41338242047c0338c10825f0e4c155810e823b0e4414f810f821e0afc17f90368037002c009801b011a20ba07cc0f90c52056208dc1f50871043e81582e3204d042614682d10eb103fe12e82511bd502be6f6823d1bfd014607f8051015e043ca6c8045204204241768198821f042402882fb05ca052a084c0ff00a202bc08e8e2717ae0b840a58109021e0c94114410f85ce08a409181f509ee1244952410980a202bc07f8e27021239041958e3d094224c2084c10f1c82014471382e102962f5c07f80af023a0b9c084804504fd043e02880af01fe389c170814b02030b948c440ff80a203fc71382e31c6903fe15c82ed211103964ce82ad126d014607f805101c903fe07286271c7e0c8407f8101109221bc0908301030237344b48e3c82030c046d540ff81ca0c0472040e581ca03fc90c8101048e405a080d2412432039407f906f20061fd430282411f9103fe0728e1b248238d2072c2b91c3603941578e2e81cb0b948108639243217f2064c0c905c60bfc77e40c99e060afc77f40bf87261c3423a82e31de102163258325017e4494192820900ee02e404281c8817f408430282088163423c15c8e2a810b16dc17180852166061c7f4408585c6128485a407387261a241c8402780e6009c17482f706721872039c0270246046c01ac2db051242c2013c03500e6009c058808880e702240398027017e045c15e8351010902fe76482ff1d7d0216003821f01c901ce07f82e900e6089c064803501ea18b415a80bf053a009c08d833905ee0a3413b94b50c86021459d86f3167d03fe01a8417089603d2072c5eb14f102fe0648121004e02c61bc80fe80e7032403980b1017e059415782e1200249b47fe40bf82ca0bec6fe40b182420de495592a080e701cc05882ff017e486480840bf819201cc9368120816301cc90c8ffe80e703d401ac64b004f03941a482bd0da60d9c01380a30346043c04c8034804f0af416482a704620de4075812105ee04040ea88910042009c05f80b100e61bd41b18af514810396072811b85d20a8a072c2bd011203d40338289000e0392087c231030649b40878189269e047a087c18300720d5c1b8410186c20bdc435860105d21c243728e3f0a6503fe0d182ee81ef07dc37980d681c33de47b884a91d21037608780f706460aec7b940d9847a3f62041c2bf1e61014617f813a80231c340d440078066196c0288295000e004404980e12435017e07f80828023065c0038051052a196c01986d301260044172921b2982082407091a700164652008c0070a460142003c011000e028a00ec1e51c9206aa008c10100221b3c16886d3059201441738295003a0b940d3805f14ca03645be86f3025e181c917813281b3007400882c905a2014414a82e70da61b3c080805f14ca069c011820905ca060c29d865b0066046c00f886f01ba4f4c07080d91682009401e93c1034104be09782ff057e422a097d05d05c641c208dc58f01ae1bcc0ec825b10a6215440687ff09e613bc09b8561025e121a02fc1a700460b9429d803303de) (ReplayFast.packedGroup 6 0x356418e82ef000604ba025c00f011e009c174853b00020054034800d00be00f404581310d32012c1b794af25ea15dc29c871322424494453815906b6084439c85a70ec5012e04780a9028e047200ac015008f0a44047802585ca009a00ac025002a011c15a91850c520fdc0f54047851213f424c82f10ae200be03182b6804b0a242ff8c5f093213f40108065056a212415b40218072022a00ac49700d5003e018864b00020054023800f0082059407a4015808208b2000d219009600940278d0f00020094027804b002a0084021812300124a040b1802f295614fc2918052805f4a0401792190f2e2e3c5f4807d019d0086000802f004a013c02580152432008402e80730f2e1b9c5f480cf00f61acc03ec1790662070203dc2c902d901ce90c832100da44ec97785d30d2a088c076809b07ea0c1202ec0250042005411093b30ba645b4a7d84988043013c9c592e113950006012804f0002012c00a921900420154013806905d214540dd8d0f00220e449e9807c809f019c01e808a8043012c0128021243245746874021809600540af802522ba012c00a83910042148c0274021804a4574025801501120e4c18783110722457402e92190a4201cc01083f901da2fa4067821100fe38647018e391b7a0a74276810312b900960259219087a01ec02085210a46009404380a515d20e44039802107f203b412180cf042201fc0b940878a2a148c290804105d248642e48391072601cc9e983b1037601f60998071864201b405d4025809601ec28a85230a420b9402082e9243214fc01283350b92100c16484050586272c019813305de1124a5a81bb00fe03c40ed800307660e3c18f9269016e0c4c476871f1be1009603d85230a7e00540258041243210f414480a50ffa053c7f58225048623b403880cf04220092038c3f300e22324106811880f70054025805280e3486446482b5056244941074053887a009c0528088809f05f406e402180420fdc039404b8c4e19243028015013245c43138e3f24da48640ef804105ca192490685210c9617fc0d2815902120c5c4b28299046a0e4403982fd1866252200ad241009e48641448015004e21dc050848b02450056027921910ee005432d8489061a02cc049804b06d24082025d219009e21dc144809d11da14a408689370062058c96280a104ce0234012c07f1be100560279219002a1b5c2b181e100fa009404388ed011a37c2012d219009e343c0259021112a22d41994015a432013c68788770c5a4a04977807117d200542ea842d0c221ff404e8103126e00c42c282c907220e4c35b805321ea1484133807b1c020b3c0734015a502002400a82e92432013c43b8439004a45ec172817a8167182433d40a1809e0b9481087fd1fd502361578e00809f019c027408b811a0154045409d91da1b2c2ae4087926e114c072402b83a600ac2f785a4809f22bc01f805501190126a8180491bd209847dd404984a609547084047835e013a022c041037e0d1c21e8c5a805f00c4325835d005e011c1158044808f06fc21e804105d20b6c0bb84dd0abe0dcc0d78106808b00bc0df843d008203d2017c045008e0e24024802f070e0d7402082e9067e08c434b812500aa259418940558082009a022c04903e2011c1c4835d05d203cc043833f1b2e1a5c45c804503d20152043c6ef03e225e40238387071201241ae8087080a100c037818100820ba4199813d09f606c404e8578810f0c94037404980820222023c04702ee02ca023c0470082072c0e6835d0d2e04a40a8804906fa05a2023c0a10082072c0e6812903020ba40238143010d011e0a88049008e05a490c8256816701040e681cb028206040448183047602ca050c041039605bc0b881cd030605a429680a106ba051448c82391a1d060e02081cb02e2073428380490142060c0a281b483070124629843a830315ac10941798cae1a6c34e8a2c82ef05dc0a282df10d205e4007816482f3051416f81cd071205e40188776810f08ec043417985b60d1a0bbc2df028a08c41b6415982b205e40fd815902ee05e6144835e82ef060453e8177030606040ac8a7314ba2a0c0f186f31576096c0cf907e82ef060c0c0817702f214ec1fe837f07c6061c541826b0aea099438b8c14830f060453e418382b20a341af418182b20c920bcc159057905de018899682b300c44cb817702b20b241328a5d078e0dfc17b93d314fa4fd4527415982b205de1688a8282b305641f182f705a200c41e3818321fa4cc40c0835b06fe05e4426817727a620a20c1c2f714f906061e383e321fa4cc41bf817918aa4f4c4d6417793862cdc2ac8b3081bb030406e40db8112036c116417391da37c20b5c4a51d69059601381cd007e0e720b1c2c90db505861bb82e3057238a20a9c53d02a615f208cc2c90db900c61748041067200c417b843311ae4624010804118a6046405082c902c20a5c1c54161804200c417b843318a600c417b88d723120104a6090b10f0e18748b981c502d604641648027039e2742018c04102be00c40758e3f004249940fc403182be010401382e924da0af419c803082bf010404480f5087a06fa0acc2c914b905360f68ad68297423c17f9060826f027c0c280c8824f056417682b91f01043e476810f1bda0b8c6f8410f85da093a05fc14d02ed00a605f802881fb)) (q (ReplayFast.packedGroup 6 0x2c011804f243246b2005c027000e003c14a8033003e009417480550022002c04f4011804e003c14a803305d20154008800b8266019c28a87ad011645b42c0800b0bbe000402d4011830a009c02a800d05ca00949f180c8800f009c00f82e5004a0ba402a81350242082405f92ef000e0bbc0c680fb030a004419e80291b7a38dc9a286c3025a02b486a830f24b605ca014c027003e004429f82e9067a009405f813500aa0bbc0c280fb031a0b9420d815b004a0bfc3658db714aa4d141c180ad025900460128027003e04d402a82ef01f608240918121012a00441c893d300e1001e012820902424bbc091802703861b5c14a865b000e024c2468084804b009c01282e500ed0096012811b0bae0002010c159040a05ac81c400f857a00742918021057e0154292800f00524a848074029803a148c01082bf25ca0362007c01d0a46008421082bf0296003c0144021803a148c010802d02750086016801d0a4600ac01080f320c23b0c02c84a3006a0d0440091af0a4a111c30f9080806b1ae4361911f20f900ae18481590c950086192801d046e01541a582710c3a0344051852500420bfc15f908f0052066c00780c71e090086192801d046e01541a582710c3a034405185250042066c00780c71e01008600e906105c641d49728fcd0042489c11e90068053108415e801d00420afc972922701b2403a010d03d057e40ca00ec02b003a00ec01092ef007e015400e80210696009c08b8271014600ec03380350052192c053818524d63c0417f8f0a8043007401d80670042047a01fd26d0db500ee02a8035003a00a41748325007600fc19a80a2807f03440138055030a00fc782403b85d20c940138055006a0074014833501a2028c0c2803b019200fea17926a8077009c325803b00c20afc9358f008077056415f84a31d8500d600e802d85d20c9419a861c805700740478045003b00d400e802b05720bfc710863901621484723916d244600b2015c01d006a0ae431c80b10c6200cc5f08e4705fe3884015802d8e3e3912015c5d30bbe13fc9e7870908660a341ba84891fd5007601a802d1c7600743138041020204fa00ec02d1c7600ac01f8e2b064200b471d864b003a1b34721803b1b5d00760168e3b005600fc715801d1c42014423f804725de31e4090892e808f00b471d86d90c9500fe21e801d027d00ae0168e3b005600fc01a40418bbe000201bc0010bae1922016c02d008200da021c31702b100de09f8301243200da020c03505da0104123924b201d010600e803f8512146c15b403b894a0562016c30101fa02c419290211fd24864016403580f200d401d82af05f638ea01dc079006a03bc719403585d20c9414d8289231100b6120901e805300a4798802d006a3cd417082ed1e6e373c0208046806b00b40148f3122e2002419294d8805b00a47988f3b05720b8c1578dcf1e6a3cdc90985211e7e1c7c7a0402981d21084180808324da373a00ec3252311006e291812a801f0d6c01e803b00820244034829f0e1a03e406592bc800b055c7494003887a008c3688159057e0382000c0150006000400d820900360b94001800f0002408400f82e900520074024810f005a14fc002812725f614e427280350242048c06a80df278100d60e38035060605344ce4035923625ac0ad8942800b006c000800f000600741729021009200b41c1949302c20014037402d85ca00b41c980b1024e4f4c3bb862102360302016c29f072200d200ec01b003e0b948108003001e0004024801d021e2094317820d0dba0b24093812110de030200ec2e902c61b5c1c883930c12083433f84932722081c38481270246501c00e81608037192c14c80030002006c4248623005748fc09f401b8c96006c91f86250c520b94a6c8009001648aca7582e902a605640168003001e00040158877046a0e441c9817f297652fc18c82b30a3205f448383370f46128c0cc401b8c960ba40ac802d0006003c000802f015608340288bc300360e441a292270a7100be01782ed0602091c7fe402f815e128415f8e1c803702d400d80ff04a20afc6f6402d8c9600b4001828900a21b4c1af402d8cb6000c00780010c9618141729021253e1924174849906ce2f0c31180431a7611e429c86d9076e22dc16480c10031006e129825d005a3eda001c00f011e000c007800105120bcc00d82ef05ca003432593e3003e0d4c01f804a8037003c1448003059a000419d800d27a609bc04585ef007e1264017811c80070a2417482a3001e0134174800300020a24172808f0c96056445b92f7056e006c42489b5007213f49508843047a1fe475584a52019013600a804d0006003c172808f001a4f8c00f800100a622dc02e804b02ce532202ec21b04ea213a029c2e5001a4f8c00f82ef009600fc10d884f2042022c8f680650ac608048d6404d802a000c00782e5001a4f8c00f800105321acc177804b0436158c026803f011501363598061141205e4108804c809704dc011401585d20ce2001c0530096000c01f800f002a022c2d0805d00ca020202ec03f001a009c04588a3054a0b94911828f27c640840bf404b800600fc007805305ee038c21c804b0115014e007808e8097449461c40038002003c00a808f001a009c03482e90096224c03285ef24d6126417885770a72098c93e85870d5e) (q (ReplayFast.packedGroup 5 0x60018001038d001e0008003038e24c2000c00900620b240008139000d000600482c90cf2002c00695170d2e0002006c003020a0562005c00905920c92004c003001200c4047800b002a036a005c00300120af41188031011e001c368827301d648fc31282688013000c018808f000e002400580c1001a006409394ab247e1aac555400b8006002417482e50062023c00383fb03ce4f4c00f8391053e08cc05a918929d60a24085800f056d002617480070a46111400180310182148c290921905ca023c003801100260024036800b0c2a0a7c687924102b900460019171171e005c05f400d800600c4060812703ae0062005c00700620e441c98b8900ea0bf2003c0070062002c16483f527a60b2a005c0430006001c00582cd0062023c019800d05a2004400e82e5052a079c9e9801b07560e841c8829f016a06b42fd401d802200840018031011e001c011933d07220a7c00e81908047000c018808f000e54440118025053e08749208190804b0d54593871b055648fc0c84023800600c4047839107260fe4344871b247e0c8407540218022001c9e980030062023c1c8829f032a068c15c8e0e8023000c003800f0062023c166817d07220a7c0088190803b1b449208020802300c419c80570221003e00182d10062023c1728523003e4f4c0ba8391053e02d42fd91bb20420452006c0030062023c00e817d02a9002e0018031121d001e001800702b20a640824007800600c40608003128205640188007099e033c99d86a505b22452003c003128225241968159001a0b9407680310016001c03f8da0801b000c0ac82e906720412005c00301a6033404b40078006023a002c1591501000e01380070c960b9401280550016004400786d10592008c014811702b2003497b88b70186001400188fc801b009c003864b0016004401481170056003c01c808b0026015416486d3001a0b9417482a90afa00b49f180c5022a0e44000c0bd000100b602a93e3266900ae00782c90da201541c9870d004100a60118027000e192c008800f05921b4c02a82e505d20aa42be80250b42126401e80a30406035c0c580f704b641dc2418e788047001c3258011001e0b24369805527a609bc57d829f011600f401c81488023002c003864b004a0044368813e80230094005813f004e001c32582e505d20aa40058025003215f4089812302b201541648011004603dc0514023800e009405c8d3b005e18a401b4011800e192c164802500aa4f4c57d829f0169002e04c8007804e007c01282e900aa001c007800b05de028c16480111396047400084e3251d004600580550082028a005c007004a) (ReplayFast.packedGroup 0 0x40028303000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32640 : (runProg 6 (evenMask 217) (s32640,get4 s32640 0) p32640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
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
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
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
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h24 h40 h60 h63 h64 h78 h80 h84 h88 h100 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have good : Claims4 f s32640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,Z7591,(R u1 Z3 1)⟩,⟨(R Z798 u14 14),(R (R Z5064 u14 14) u78 78),(R Z798 u14 14),(R Z798 u14 14)⟩,⟨(R Z1629 u64 64),Z6064,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2550 113),Z6811,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z163,(R (R Z4122 u14 14) u78 78),(R Z7768 u64 64),Z163⟩,⟨Z1114,(R (R (R Z5168 u14 14) u78 78) u103 103),Z1114,Z1114⟩,⟨(R u40 Z1937 40),Z6278,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2775,Z7019,Z2775,Z2775⟩⟩,⟨⟨(R u40 Z362 40),Z4608,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨Z1330,(R Z5469 u100 100),Z1330,Z1330⟩,⟨Z2177,Z6494,Z2177,Z2177⟩,⟨Z2989,(R Z7256 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z559,Z4894,Z559,Z559⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5725 u103 103),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2328 109),Z6684,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3317,(R Z7455 u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,Z7625,(R u65 Z31 65)⟩,⟨(R Z932 u84 84),(R (R Z5100 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨(R u49 Z2591 49),(R Z6847 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,(R (R (R Z4152 u14 14) u78 78) u100 100),(R Z7822 u64 64),Z247⟩,⟨(R u24 Z1158 24),Z5224,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u40 Z1983 40),(R Z6330 u80 80),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z2801 63),Z7088,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4751 u14 14) u78 78),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1359,Z5538,Z1359,Z1359⟩,⟨(R u107 Z2223 107),Z6542,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u60 Z3055 60),Z7318,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z580,Z4922,Z580,Z580⟩,⟨(R u93 Z1484 93),Z5807,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2384 45),(R Z6733 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3373,(R Z7486 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,Z7715,(R u65 Z66 65)⟩,⟨(R u20 Z992 20),(R (R Z5120 u14 14) u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1787 u43 43),(R Z6168 u64 64),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z6877 u64 64),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z296,(R (R Z4183 u14 14) u78 78),Z7846,Z296⟩,⟨(R u24 Z1204 24),Z5256,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u40 Z2042 40),Z6368,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u24 Z2847 24),Z7131,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z499,Z4773,Z499,Z499⟩,⟨Z1393,Z5587,Z1393,Z1393⟩,⟨(R u60 Z2256 60),Z6580,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7397 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z611,Z4970,Z611,Z611⟩,⟨Z1500,Z5986,Z1500,Z1500⟩,⟨(R Z2484 u80 80),Z6765,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3506,Z7520,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R Z7740 u64 64),(R u65 Z115 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R (R Z5143 u14 14) u78 78),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R u40 Z1829 40),Z6224,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2748,Z6948,Z2748,Z2748⟩⟩,⟨⟨Z334,Z4388,Z334,Z334⟩,⟨(R u24 Z1225 24),Z5420,(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨(R u109 Z2116 109),Z6412,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2907 49),(R Z7200 u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z539,Z4822,Z539,Z539⟩,⟨(R u60 Z1417 60),Z5648,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2306 45),(R Z6650 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3209,(R Z7434 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z767,(R (R Z5013 u100 100) u103 103),Z767,Z767⟩,⟨(R u29 Z1556 29),(R Z6026 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),(R Z6790 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,Z7552,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3706,Z7598,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5069 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u88 88),Z6082,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2554 113),(R Z6817 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4132 u14 14) u78 78),Z7782,(R Z189 u100 100)⟩,⟨Z1139,(R (R Z5176 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1956,(R Z6294 u80 80),Z1956,Z1956⟩,⟨Z2779,(R Z7033 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u24 Z367 24),(R Z4636 u103 103),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1342,(R Z5484 u103 103),Z1342,Z1342⟩,⟨Z2183,Z6508,Z2183,Z2183⟩,⟨(R Z2993 u124 124),Z7280,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z568,(R (R Z4906 u14 14) u78 78),Z568,Z568⟩,⟨Z1451,Z5736,Z1451,Z1451⟩,⟨(R u45 Z2332 45),Z6696,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3321,(R Z7468 u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,Z7690,(R u1 Z36 1)⟩,⟨(R u20 Z941 20),(R (R (R Z5105 u14 14) u78 78) u100 100),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1735,Z6130,Z1735,Z1735⟩,⟨(R u113 Z2605 113),Z6853,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z270,(R (R (R Z4158 u14 14) u78 78) u103 103),Z7830,Z270⟩,⟨Z1186,Z5233,Z1186,Z1186⟩,⟨Z1996,(R Z6340 u80 80),Z1996,Z1996⟩,⟨Z2817,(R Z7094 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4756 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R Z5551 u103 103),Z1369,Z1369⟩,⟨(R u107 Z2230 107),Z6550,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u60 Z3062 60),Z7347,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z584,(R Z4927 u100 100),Z584,Z584⟩,⟨(R u93 Z1488 93),Z5954,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2397 45),Z6742,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3385,Z7494,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,Z7721,(R u65 Z70 65)⟩,⟨(R u24 (R u20 Z996 20) 24),(R (R Z5127 u14 14) u78 78),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R u107 Z1811 107),Z6180,(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R Z6886 u80 80),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z300,Z4210,(R Z7852 u64 64),Z300⟩,⟨(R u24 (R u20 Z1208 20) 24),Z5266,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨(R u40 Z2047 40),Z6382,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u40 (R u24 Z2856 24) 40),Z7152,(R u40 (R u24 Z2856 24) 40),(R u40 (R u24 Z2856 24) 40)⟩⟩,⟨⟨(R Z506 u78 78),Z4799,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1402,Z5603,Z1402,Z1402⟩,⟨(R u60 Z2261 60),Z6588,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7405 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z615,Z4977,Z615,Z615⟩,⟨(R u29 Z1505 29),Z5994,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),Z6772,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3559,Z7526,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3978 u14 14) u78 78),Z7751,(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,(R Z6236 u80 80),Z1833,Z1833⟩,⟨Z2754,Z6982,Z2754,Z2754⟩⟩,⟨⟨(R Z348 u103 103),Z4426,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1281 93),Z5432,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,Z6424,Z2150,Z2150⟩,⟨(R u113 Z2934 113),(R Z7214 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z544,Z4836,Z544,Z544⟩,⟨(R u20 Z1421 20),(R Z5667 u100 100),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2315 109),Z6658,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7439 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),Z5027,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6034,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2517 113),Z6795,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3619,(R Z7556 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,Z7612,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5090 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6090,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z6833,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z4138 u14 14) u78 78),Z7789,(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1143 u88 88),Z5208,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1968,(R Z6306 u80 80),Z1968,Z1968⟩,⟨Z2783,(R Z7072 u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u40 Z371 40),Z4734,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1348,Z5516,Z1348,Z1348⟩,⟨Z2187,Z6516,Z2187,Z2187⟩,⟨(R Z2998 u124 124),(R Z7291 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z572,(R (R Z4910 u14 14) u78 78),Z572,Z572⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5763 u100 100) u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2356 109),(R Z6708 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3333,(R (R Z7473 u64 64) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3820,Z7694,(R u1 Z41 1)⟩,⟨Z981,(R (R Z5110 u14 14) u78 78),Z981,Z981⟩,⟨Z1757,Z6144,Z1757,Z1757⟩,⟨(R u113 Z2615 113),Z6866,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z277,(R (R Z4163 u14 14) u78 78),Z7835,Z277⟩,⟨(R Z1195 u88 88),Z5240,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2034 40),(R (R Z6348 u64 64) u80 80),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z2836 u103 103),Z7103,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,(R Z5559 u103 103),Z1382,Z1382⟩,⟨(R u107 Z2237 107),Z6560,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u60 Z3072 60),(R Z7361 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z594,Z4932,Z594,Z594⟩,⟨(R u93 Z1492 93),Z5962,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6748,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3434,Z7498,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,Z7727,(R u1 Z91 1)⟩,⟨(R u24 (R u20 Z1000 20) 24),(R (R Z5131 u14 14) u78 78),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1821,Z6194,Z1821,Z1821⟩,⟨(R u113 Z2708 113),Z6923,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z315,Z4322,Z315,Z315⟩,⟨(R u24 (R u20 Z1213 20) 24),Z5280,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨(R u40 Z2053 40),Z6392,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2871,(R Z7169 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z510 u78 78),Z4809,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1408,(R Z5617 u103 103),Z1408,Z1408⟩,⟨(R u107 Z2275 107),(R Z6598 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3196,(R Z7409 u80 80),Z3196,Z3196⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4991,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),Z6006,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),(R Z6779 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3572,Z7533,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4004,Z7756,(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z5155 u14 14) u78 78) u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1837 40),Z6250,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2764,Z6988,Z2764,Z2764⟩⟩,⟨⟨(R Z352 u103 103),(R Z4522 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1293 93),Z5439,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,Z6432,Z2159,Z2159⟩,⟨(R u60 Z2957 60),Z7239,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u107 Z548 107),Z4852,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1425,Z5678,Z1425,Z1425⟩,⟨(R u109 Z2319 109),Z6668,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3306,(R Z7444 u80 80),Z3306,Z3306⟩⟩,⟨⟨Z784,Z5047,Z784,Z784⟩,⟨(R u93 Z1580 93),(R Z6044 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,Z6800,Z2522,Z2522⟩,⟨Z3635,Z7578,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,Z7619,(R u65 Z27 65)⟩,⟨Z926,(R (R (R Z5094 u14 14) u78 78) u103 103),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6106,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),Z6842,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4146 u14 14) u78 78),Z7818,(R u65 Z232 65)⟩,⟨(R Z1147 u88 88),(R Z5214 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1973 u104 104),(R Z6314 u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2787,(R Z7079 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4742,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1355,Z5527,Z1355,Z1355⟩,⟨(R u107 Z2219 107),Z6528,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u107 Z3041 107),(R Z7305 u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z576,(R (R Z4914 u14 14) u78 78),Z576,Z576⟩,⟨(R u29 Z1470 29),(R Z5779 u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2361 109),Z6718,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3352,(R (R Z7478 u64 64) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,Z7701,(R u65 Z62 65)⟩,⟨(R Z986 u84 84),(R (R Z5116 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1762 u100 100),Z6154,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2628,Z6871,Z2628,Z2628⟩⟩,⟨⟨Z289,(R (R Z4172 u14 14) u78 78),(R Z7841 u64 64),Z289⟩,⟨(R Z1199 u88 88),(R Z5250 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 Z2038 40),Z6360,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2840,Z7124,Z2840,Z2840⟩⟩,⟨⟨Z475,(R (R Z4766 u14 14) u78 78),Z475,Z475⟩,⟨Z1388,Z5567,Z1388,Z1388⟩,⟨(R u107 Z2241 107),(R Z6568 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7384,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z601,Z4955,Z601,Z601⟩,⟨(R u93 Z1496 93),Z5974,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2467,Z6755,Z2467,Z2467⟩,⟨Z3463,Z7515,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3879,Z7735,(R u1 Z101 1)⟩,⟨(R u20 Z1004 20),(R (R (R Z5138 u14 14) u78 78) u100 100),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u40 Z1825 40),Z6214,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2731,(R Z6941 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z328,Z4362,Z328,Z328⟩,⟨(R u24 (R u20 Z1218 20) 24),(R Z5290 u103 103),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2083,(R Z6400 u64 64),Z2083,Z2083⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7191 u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z517,(R Z4816 u100 100),Z517,Z517⟩,⟨Z1412,(R Z5627 u103 103),Z1412,Z1412⟩,⟨(R u45 Z2298 45),Z6634,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3205,(R Z7417 u80 80),Z3205,Z3205⟩⟩,⟨⟨Z729,Z5005,Z729,Z729⟩,⟨(R u93 Z1535 93),Z6014,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),(R Z6784 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,(R Z7538 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4050 u14 14) u78 78),Z7761,(R u20 Z158 20)⟩,⟨(R u24 Z1107 24),(R (R Z5161 u14 14) u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z1906 109),Z6260,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2771,Z6998,Z2771,Z2771⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4560 u100 100) u103 103),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1322,Z5459,Z1322,Z1322⟩,⟨Z2165,Z6442,Z2165,Z2165⟩,⟨Z2965,Z7246,Z2965,Z2965⟩⟩,⟨⟨Z555,Z4874,Z555,Z555⟩,⟨(R u60 Z1429 60),Z5700,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2323 109),Z6678,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7449 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z794,(R (R Z5060 u14 14) u78 78),Z794,Z794⟩,⟨(R u93 Z1591 93),Z6052,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2530 49),(R Z6805 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3645,Z7586,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,Z7592,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1639,Z6066,Z1639,Z1639⟩,⟨(R u113 Z2551 113),Z6812,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z172,(R (R Z4124 u14 14) u78 78),Z7776,Z172⟩,⟨Z1127,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1127,Z1127⟩,⟨(R u40 Z1940 40),Z6280,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2776,Z7024,Z2776,Z2776⟩⟩,⟨⟨(R u40 (R u24 Z363 24) 40),Z4616,(R u40 (R u24 Z363 24) 40),(R u40 (R u24 Z363 24) 40)⟩,⟨Z1333,(R Z5471 u100 100),Z1333,Z1333⟩,⟨Z2178,Z6496,Z2178,Z2178⟩,⟨Z2990,Z7259,Z2990,Z2990⟩⟩,⟨⟨Z565,Z4896,Z565,Z565⟩,⟨Z1440,(R Z5727 u103 103),Z1440,Z1440⟩,⟨Z2329,(R Z6688 u64 64),Z2329,Z2329⟩,⟨Z3318,(R Z7457 u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R Z7629 u64 64),(R u65 Z32 65)⟩,⟨(R Z933 u84 84),(R (R Z5102 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1723,Z6120,Z1723,Z1723⟩,⟨(R u113 Z2602 113),Z6849,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z263,(R (R Z4154 u14 14) u78 78),Z7823,Z263⟩,⟨Z1161,(R Z5225 u100 100),Z1161,Z1161⟩,⟨(R u40 Z1984 40),(R Z6332 u80 80),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z2804 63),Z7089,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4753 u14 14) u78 78),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1360,(R Z5542 u100 100),Z1360,Z1360⟩,⟨(R u107 Z2224 107),Z6544,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u60 Z3056 60),(R Z7319 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z581,Z4923,Z581,Z581⟩,⟨(R u93 Z1485 93),(R Z5828 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6734,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3375,(R (R Z7487 u64 64) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,Z7716,(R u65 Z67 65)⟩,⟨(R u20 Z993 20),(R (R Z5122 u14 14) u78 78),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1788,Z6170,Z1788,Z1788⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z6880 u64 64),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4184 u14 14) u78 78),(R Z7847 u64 64),(R Z297 u78 78)⟩,⟨(R u24 Z1205 24),(R Z5258 u100 100),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u40 Z2043 40),Z6376,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u40 (R u24 Z2850 24) 40),(R Z7136 u64 64),(R u40 (R u24 Z2850 24) 40),(R u40 (R u24 Z2850 24) 40)⟩⟩,⟨⟨Z500,(R Z4776 u103 103),Z500,Z500⟩,⟨Z1394,Z5591,Z1394,Z1394⟩,⟨Z2257,Z6582,Z2257,Z2257⟩,⟨Z3158,(R Z7398 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z612 u80 80),(R Z4971 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1501 29),Z5988,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6768,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3540,Z7522,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,Z7748,(R u65 Z116 65)⟩,⟨(R u20 Z1009 20),(R (R Z5144 u14 14) u78 78),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u40 Z1830 40),(R Z6230 u64 64),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2749,Z6950,Z2749,Z2749⟩⟩,⟨⟨Z340,(R Z4390 u103 103),Z340,Z340⟩,⟨Z1254,Z5422,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2121 107) 109),Z6414,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z541,Z4824,Z541,Z541⟩,⟨(R u20 Z1418 20),Z5658,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6652 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7435 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),(R Z5014 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6028 u64 64),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2514 113),(R Z6791 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3614,Z7553,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,Z7599,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5071 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),Z6084,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),Z6829,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4134 u14 14) u78 78),Z7784,(R (R Z190 u84 84) u100 100)⟩,⟨Z1140,(R (R Z5183 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1957,(R Z6296 u80 80),Z1957,Z1957⟩,⟨Z2780,Z7039,Z2780,Z2780⟩⟩,⟨⟨(R u40 Z368 40),(R Z4644 u103 103),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1344,(R Z5486 u103 103),Z1344,Z1344⟩,⟨Z2184,Z6510,Z2184,Z2184⟩,⟨(R Z2994 u124 124),(R Z7282 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z569,(R (R Z4907 u14 14) u78 78),Z569,Z569⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5753 u100 100) u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2334 45),(R Z6700 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3325,(R Z7469 u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,Z7691,(R u1 Z38 1)⟩,⟨Z962,(R (R Z5106 u14 14) u78 78),Z962,Z962⟩,⟨Z1736,Z6132,Z1736,Z1736⟩,⟨(R u113 Z2612 113),(R Z6855 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z271 u14 14),(R (R (R Z4159 u14 14) u78 78) u103 103),(R Z7831 u64 64),(R Z271 u14 14)⟩,⟨Z1187,Z5235,Z1187,Z1187⟩,⟨(R u40 Z2031 40),(R Z6342 u80 80),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2820,Z7098,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4757 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,Z5552,Z1370,Z1370⟩,⟨(R u107 Z2231 107),Z6552,(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨(R u60 Z3066 60),(R Z7352 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z585,Z4928,Z585,Z585⟩,⟨(R u93 Z1489 93),Z5956,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6743,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3386,Z7495,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R Z7722 u64 64),(R u65 Z71 65)⟩,⟨(R u20 Z997 20),(R (R (R Z5128 u14 14) u78 78) u100 100),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6182,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z6907,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z308,(R Z4222 u103 103),Z308,Z308⟩,⟨(R u24 Z1210 24),(R (R Z5269 u100 100) u103 103),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u40 Z2048 40),Z6384,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u40 (R u24 Z2859 24) 40),Z7159,(R u40 (R u24 Z2859 24) 40),(R u40 (R u24 Z2859 24) 40)⟩⟩,⟨⟨(R Z507 u78 78),Z4802,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1405,Z5606,Z1405,Z1405⟩,⟨(R u60 Z2262 60),Z6590,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7406 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4979,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1507 29),Z5996,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2491 49),Z6773,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3563,Z7528,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3980 u14 14) u78 78),Z7752,(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5150 u14 14) u78 78) u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z6238,Z1834,Z1834⟩,⟨Z2757,Z6985,Z2757,Z2757⟩⟩,⟨⟨(R Z349 u103 103),(R Z4438 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1286 93),Z5434,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,Z6426,Z2151,Z2151⟩,⟨(R u113 Z2939 113),Z7216,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4841 u103 103),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5668 u100 100),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2316 109),Z6660,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7441 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z776,(R Z5029 u103 103),Z776,Z776⟩,⟨(R u29 Z1567 29),Z6036,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),Z6796,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3620,Z7559,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,Z7614,(R u65 Z24 65)⟩,⟨Z883,(R (R Z5091 u14 14) u78 78),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6092,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,(R Z6838 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4140 u14 14) u78 78),(R Z7790 u64 64),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),Z5210,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,(R Z6308 u80 80),Z1969,Z1969⟩,⟨Z2784,(R Z7073 u80 80),Z2784,Z2784⟩⟩,⟨⟨(R u40 (R u24 Z372 24) 40),Z4736,(R u40 (R u24 Z372 24) 40),(R u40 (R u24 Z372 24) 40)⟩,⟨Z1349,Z5521,Z1349,Z1349⟩,⟨Z2188,Z6518,Z2188,Z2188⟩,⟨Z2999,(R Z7292 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z573,(R (R (R Z4911 u14 14) u78 78) u100 100),Z573,Z573⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5764 u100 100) u103 103),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2357 109),(R Z6712 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3339,(R Z7475 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R Z7696 u64 64),(R u1 Z42 1)⟩,⟨(R Z983 u84 84),(R (R Z5111 u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1759 u100 100),Z6146,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2616 113),(R Z6868 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z283,(R (R Z4164 u14 14) u78 78),(R Z7836 u64 64),Z283⟩,⟨(R Z1196 u88 88),Z5242,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2035 40),Z6350,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7106 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4761 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1383,(R Z5561 u103 103),Z1383,Z1383⟩,⟨(R u107 Z2238 107),Z6562,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7364,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z595,Z4935,Z595,Z595⟩,⟨(R u93 Z1493 93),Z5966,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R Z6749 u80 80),Z2435,Z2435⟩,⟨Z3437,Z7499,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,Z7730,(R u1 Z92 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R (R Z5133 u14 14) u78 78),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1822,Z6198,Z1822,Z1822⟩,⟨(R u113 Z2713 113),(R Z6932 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z320,Z4334,Z320,Z320⟩,⟨(R u24 (R u20 Z1214 20) 24),(R Z5285 u103 103),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨(R u40 Z2054 40),Z6394,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2877,(R Z7173 u80 80),Z2877,Z2877⟩⟩,⟨⟨(R Z511 u78 78),Z4811,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1409,Z5620,Z1409,Z1409⟩,⟨Z2281,(R Z6600 u64 64),Z2281,Z2281⟩,⟨Z3197,(R (R Z7410 u64 64) u80 80),Z3197,Z3197⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4994 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z6008,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),(R Z6780 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3574,Z7534,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,Z7757,(R u65 Z130 65)⟩,⟨Z1095,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1095,Z1095⟩,⟨Z1838,Z6254,Z1838,Z1838⟩,⟨Z2768,Z6989,Z2768,Z2768⟩⟩,⟨⟨Z353,Z4538,Z353,Z353⟩,⟨Z1304,Z5441,Z1304,Z1304⟩,⟨Z2160,Z6434,Z2160,Z2160⟩,⟨(R u60 Z2958 60),Z7241,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z550,Z4854,Z550,Z550⟩,⟨(R u60 Z1426 60),(R Z5680 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2320 109),(R Z6672 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3310,(R Z7446 u80 80),Z3310,Z3310⟩⟩,⟨⟨Z785,Z5052,Z785,Z785⟩,⟨(R u93 Z1581 93),Z6046,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),Z6801,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3641,Z7581,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,Z7620,(R u65 Z28 65)⟩,⟨Z927,(R (R Z5095 u14 14) u78 78),Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6110 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),Z6843,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4147 u14 14) u78 78),Z7819,(R u65 Z233 65)⟩,⟨Z1148,Z5215,Z1148,Z1148⟩,⟨(R Z1974 u104 104),(R Z6316 u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2795 63),(R Z7080 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4743 u103 103),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1356,(R Z5534 u103 103),Z1356,Z1356⟩,⟨(R u107 Z2220 107),(R Z6532 u64 64),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u107 Z3045 107),Z7313,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z577,(R (R Z4916 u14 14) u78 78),Z577,Z577⟩,⟨(R u29 Z1473 29),(R Z5781 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),Z6720,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3353,(R Z7481 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,Z7702,(R u65 Z63 65)⟩,⟨Z988,(R (R (R Z5117 u14 14) u78 78) u100 100),Z988,Z988⟩,⟨Z1763,Z6156,Z1763,Z1763⟩,⟨(R u60 Z2645 60),(R Z6873 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z292,(R (R Z4174 u14 14) u78 78),(R Z7842 u64 64),Z292⟩,⟨Z1200,Z5251,Z1200,Z1200⟩,⟨(R u40 Z2039 40),Z6362,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u40 Z2843 40),Z7126,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z488,Z4769,Z488,Z488⟩,⟨Z1389,Z5568,Z1389,Z1389⟩,⟨Z2242,Z6574,Z2242,Z2242⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7387 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z605,Z4957,Z605,Z605⟩,⟨(R u93 Z1497 93),Z5976,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2473,Z6757,Z2473,Z2473⟩,⟨Z3465,Z7516,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3880,Z7736,(R u1 Z102 1)⟩,⟨(R u20 Z1005 20),(R (R Z5139 u14 14) u78 78),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1826,Z6216,Z1826,Z1826⟩,⟨Z2734,(R Z6943 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z329,Z4364,Z329,Z329⟩,⟨(R u24 (R u20 Z1219 20) 24),Z5296,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨(R Z2107 u43 43),Z6406,(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7195 u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z518,(R Z4818 u103 103),Z518,Z518⟩,⟨Z1413,Z5633,Z1413,Z1413⟩,⟨(R u45 Z2301 45),Z6636,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3206,(R Z7419 u80 80),Z3206,Z3206⟩⟩,⟨⟨Z747,Z5007,Z747,Z747⟩,⟨Z1553,Z6016,Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R Z6786 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3591,Z7546,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4052 u14 14) u78 78),(R Z7762 u64 64),Z159⟩,⟨(R u24 Z1108 24),(R (R Z5163 u14 14) u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1920 u103 103),Z6270,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2772,Z7004,Z2772,Z2772⟩⟩,⟨⟨(R u24 Z359 24),(R Z4589 u103 103),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1323,(R Z5464 u100 100),Z1323,Z1323⟩,⟨Z2171,Z6444,Z2171,Z2171⟩,⟨Z2978,(R Z7247 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u107 Z556 107),(R Z4878 u103 103),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u20 Z1430 20),(R Z5717 u103 103),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2324 109),Z6680,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3314 u127 127),(R Z7451 u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z795,(R (R Z5061 u14 14) u78 78),Z795,Z795⟩,⟨(R u93 Z1593 93),Z6058,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),Z6807,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3649,(R Z7587 u64 64),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,Z7594,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5066 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1645,Z6078,Z1645,Z1645⟩,⟨(R u113 Z2552 113),Z6813,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z178,(R (R Z4129 u14 14) u78 78),Z7777,Z178⟩,⟨Z1128,(R (R Z5173 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1943,Z6282,Z1943,Z1943⟩,⟨Z2777,Z7029,Z2777,Z2777⟩⟩,⟨⟨(R u24 Z365 24),(R Z4624 u103 103),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1335,(R Z5473 u103 103),Z1335,Z1335⟩,⟨Z2180,Z6498,Z2180,Z2180⟩,⟨Z2991,(R Z7264 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z566,Z4899,Z566,Z566⟩,⟨Z1442,(R Z5728 u103 103),Z1442,Z1442⟩,⟨(R u45 Z2330 45),Z6690,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,(R Z7459 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3771,(R Z7631 u64 64),(R u65 Z34 65)⟩,⟨Z934,(R (R Z5103 u14 14) u78 78),Z934,Z934⟩,⟨Z1729,Z6126,Z1729,Z1729⟩,⟨(R u113 Z2603 113),Z6850,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4155 u14 14) u78 78),Z7825,(R Z268 u14 14)⟩,⟨Z1167,Z5230,Z1167,Z1167⟩,⟨(R u40 Z1987 40),(R Z6336 u80 80),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u63 Z2807 63),Z7091,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z406,(R (R Z4754 u14 14) u78 78),Z406,Z406⟩,⟨Z1363,(R (R Z5543 u100 100) u103 103),Z1363,Z1363⟩,⟨(R u107 Z2225 107),Z6546,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u60 Z3060 60),Z7321,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z582,Z4925,Z582,Z582⟩,⟨(R u93 Z1486 93),Z5845,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),Z6735,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3382,Z7490,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,Z7718,(R u65 Z68 65)⟩,⟨(R u24 (R u20 Z994 20) 24),(R (R Z5123 u14 14) u78 78),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R Z1789 u43 43),(R Z6174 u80 80),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6882 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z298 u78 78),Z4194,(R Z7850 u64 64),(R Z298 u78 78)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R Z5260 u103 103),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u40 Z2044 40),Z6378,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u40 Z2852 40),Z7138,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z501,Z4779,Z501,Z501⟩,⟨Z1395,Z5593,Z1395,Z1395⟩,⟨(R u60 Z2258 60),Z6584,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7400 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4972,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1502 29),Z5990,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6769,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3545,Z7524,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,Z7749,(R u65 Z117 65)⟩,⟨Z1042,(R (R Z5146 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u40 Z1831 40),(R Z6232 u64 64),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2750,Z6952,Z2750,Z2750⟩⟩,⟨⟨Z343,(R Z4392 u103 103),Z343,Z343⟩,⟨(R u29 Z1255 29),(R Z5423 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 (R u107 Z2122 107) 109),Z6416,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R u113 Z2927 113),Z7204,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4831,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1419,(R Z5663 u100 100),Z1419,Z1419⟩,⟨(R u109 Z2313 109),Z6654,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7437 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(R Z5019 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),Z6030,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,Z7554,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,Z7601,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5088 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6086,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),Z6830,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4136 u14 14) u78 78),Z7785,(R (R Z191 u84 84) u100 100)⟩,⟨Z1141,(R (R Z5185 u14 14) u78 78),Z1141,Z1141⟩,⟨Z1960,(R Z6298 u80 80),Z1960,Z1960⟩,⟨Z2781,(R Z7068 u80 80),Z2781,Z2781⟩⟩,⟨⟨(R u40 (R u24 Z369 24) 40),Z4716,(R u40 (R u24 Z369 24) 40),(R u40 (R u24 Z369 24) 40)⟩,⟨Z1345,Z5492,Z1345,Z1345⟩,⟨Z2185,Z6512,Z2185,Z2185⟩,⟨(R Z2995 u124 124),Z7285,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z570,(R (R Z4908 u14 14) u78 78),Z570,Z570⟩,⟨(R Z1462 u124 124),(R Z5754 u100 100),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2335 45),Z6704,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3327,(R Z7471 u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,Z7692,(R u1 Z39 1)⟩,⟨Z979,(R (R (R Z5107 u14 14) u78 78) u103 103),Z979,Z979⟩,⟨Z1755,Z6134,Z1755,Z1755⟩,⟨(R u113 Z2613 113),Z6863,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z273 u14 14),(R (R (R Z4160 u14 14) u78 78) u103 103),(R Z7832 u64 64),(R Z273 u14 14)⟩,⟨Z1193,(R Z5237 u100 100),Z1193,Z1193⟩,⟨(R u40 Z2032 40),(R Z6344 u80 80),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7100,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4758 u14 14) u78 78) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,Z5554,Z1376,Z1376⟩,⟨(R u107 Z2235 107),Z6554,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u60 Z3067 60),Z7353,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z591,(R Z4929 u103 103),Z591,Z591⟩,⟨(R u93 Z1490 93),Z5958,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6745,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3422,Z7496,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z7723,Z88⟩,⟨(R u20 Z998 20),(R (R Z5129 u14 14) u78 78),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u40 Z1819 40),Z6184,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R Z6916 u64 64),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z309,Z4314,Z309,Z309⟩,⟨(R u24 Z1211 24),(R Z5273 u100 100),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u40 Z2049 40),Z6386,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2867,(R Z7162 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z508 u78 78),(R Z4803 u100 100),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1406,(R Z5610 u100 100),Z1406,Z1406⟩,⟨(R u107 Z2269 107),Z6592,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3183 u61 61),(R Z7407 u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z617 u80 80),Z4980,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1509 29),Z6002,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2495 49),Z6774,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3564,(R Z7530 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3990,(R Z7753 u64 64),(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5152 u14 14) u78 78) u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1835 40),Z6240,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2762,Z6986,Z2762,Z2762⟩⟩,⟨⟨(R Z350 u103 103),Z4444,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1287 93),Z5436,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,Z6428,Z2156,Z2156⟩,⟨Z2942,Z7220,Z2942,Z2942⟩⟩,⟨⟨Z546,Z4844,Z546,Z546⟩,⟨(R u60 Z1423 60),(R Z5672 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2317 109),Z6662,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3304,(R Z7442 u80 80),Z3304,Z3304⟩⟩,⟨⟨Z782,(R Z5034 u103 103),Z782,Z782⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6038,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2519 113),Z6797,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3632,(R Z7563 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,Z7615,(R u65 Z25 65)⟩,⟨(R u20 Z894 20),(R (R (R Z5092 u14 14) u78 78) u100 100),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6096,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z6839,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4142 u14 14) u78 78),(R Z7795 u64 64),(R u65 Z221 65)⟩,⟨(R Z1145 u88 88),Z5211,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1971 u104 104),(R Z6310 u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2785,(R Z7076 u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u40 (R u24 Z373 24) 40),Z4737,(R u40 (R u24 Z373 24) 40),(R u40 (R u24 Z373 24) 40)⟩,⟨Z1353,Z5523,Z1353,Z1353⟩,⟨(R u107 Z2217 107),Z6520,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7296 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z574,(R (R Z4912 u14 14) u78 78),Z574,Z574⟩,⟨(R u29 Z1468 29),(R Z5770 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),Z6713,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3341,(R Z7476 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,Z7698,(R u1 Z43 1)⟩,⟨(R Z984 u84 84),(R (R Z5113 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1760 u100 100),Z6148,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2617 113),Z6869,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z285,(R (R Z4170 u14 14) u78 78),(R Z7839 u64 64),Z285⟩,⟨(R Z1197 u88 88),Z5245,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2036 40),Z6352,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7119,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z455,(R (R Z4763 u14 14) u78 78),Z455,Z455⟩,⟨Z1384,(R Z5562 u103 103),Z1384,Z1384⟩,⟨(R u107 Z2239 107),Z6564,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7369 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z599,Z4952,Z599,Z599⟩,⟨(R u93 Z1494 93),(R Z5970 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u40 Z2453 40),Z6753,(R u40 Z2453 40),(R u40 Z2453 40)⟩,⟨Z3460,(R Z7500 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3877,(R Z7732 u64 64),(R u1 Z99 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R (R Z5134 u14 14) u78 78),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R u40 Z1823 40),Z6210,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2719 113),(R Z6936 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z323,Z4336,Z323,Z323⟩,⟨(R u24 Z1215 24),(R Z5287 u103 103),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u40 Z2055 40),Z6396,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R Z2888 u88 88),Z7177,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z512,Z4814,Z512,Z512⟩,⟨Z1410,Z5621,Z1410,Z1410⟩,⟨(R (R Z2294 u100 100) u124 124),Z6630,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3198,(R Z7412 u80 80),Z3198,Z3198⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5000,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z6010,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R Z6782 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3575,Z7535,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z4016,(R Z7758 u64 64),Z139⟩,⟨(R u24 Z1098 24),(R (R Z5158 u14 14) u78 78),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u45 Z1873 45),Z6256,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2769,Z6994,Z2769,Z2769⟩⟩,⟨⟨Z355,Z4546,Z355,Z355⟩,⟨Z1307,Z5445,Z1307,Z1307⟩,⟨Z2162,Z6436,Z2162,Z2162⟩,⟨(R u60 Z2959 60),Z7242,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u107 Z551 107),Z4869,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u20 Z1427 20),(R Z5682 u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2321 109),Z6674,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7447 u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z786,(R (R Z5058 u14 14) u78 78),Z786,Z786⟩,⟨(R u93 Z1582 93),Z6048,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2527 49),Z6803,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3642,Z7582,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3763,Z7621,(R u65 Z29 65)⟩,⟨(R Z930 u84 84),(R (R Z5097 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6112 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),Z6844,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4148 u14 14) u78 78),Z7820,(R u65 Z239 65)⟩,⟨(R u24 Z1154 24),Z5220,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1975,(R Z6326 u80 80),Z1975,Z1975⟩,⟨(R u63 Z2796 63),Z7082,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4746,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1357,Z5535,Z1357,Z1357⟩,⟨(R u107 Z2221 107),Z6534,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7314,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z578,(R (R Z4917 u14 14) u78 78),Z578,Z578⟩,⟨(R u29 Z1477 29),(R Z5792 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2381 u78 78),Z6725,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3359,(R Z7484 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R Z7704 u64 64),(R u65 Z64 65)⟩,⟨(R u24 (R u20 Z990 20) 24),(R (R Z5118 u14 14) u78 78),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1765,Z6160,Z1765,Z1765⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6874,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4175 u14 14) u78 78),Z7844,(R Z294 u78 78)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5253,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u40 Z2040 40),Z6364,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u24 Z2844 24),Z7128,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z489,Z4770,Z489,Z489⟩,⟨Z1390,Z5577,Z1390,Z1390⟩,⟨(R u60 Z2254 60),Z6576,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7390,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z606,Z4967,Z606,Z606⟩,⟨(R u93 Z1498 93),Z5978,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2482 u104 104),Z6758,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3470,Z7517,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,Z7738,(R u1 Z103 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1827,Z6218,Z1827,Z1827⟩,⟨Z2742,(R Z6944 u80 80),Z2742,Z2742⟩⟩,⟨⟨Z331,Z4378,Z331,Z331⟩,⟨(R u24 (R u20 Z1220 20) 24),Z5303,(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨(R u109 (R u107 Z2110 107) 109),Z6408,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7197 u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z534 u43 43),Z4819,(R Z534 u43 43),(R Z534 u43 43)⟩,⟨(R u20 Z1415 20),Z5643,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2302 45),Z6644,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3207,(R Z7421 u80 80),Z3207,Z3207⟩⟩,⟨⟨Z748,Z5010,Z748,Z748⟩,⟨(R u29 Z1554 29),Z6020,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),(R Z6787 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3595,Z7547,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4062,(R Z7765 u64 64),(R u20 Z160 20)⟩,⟨(R u24 Z1109 24),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1924,Z6272,Z1924,Z1924⟩,⟨Z2773,Z7016,Z2773,Z2773⟩⟩,⟨⟨(R u40 Z360 40),(R Z4592 u103 103),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1327,(R (R Z5465 u100 100) u103 103),Z1327,Z1327⟩,⟨Z2174,(R Z6446 u64 64),Z2174,Z2174⟩,⟨Z2979,Z7248,Z2979,Z2979⟩⟩,⟨⟨(R u107 Z557 107),(R Z4879 u103 103),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5718,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2325 109),Z6681,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7452 u64 64) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z796,(R (R Z5062 u14 14) u78 78),Z796,Z796⟩,⟨Z1606,Z6060,Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z6808,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3651,Z7588,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3704,(R Z7596 u64 64),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5068 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6080,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z6815,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4130 u14 14) u78 78),Z7779,(R Z188 u84 84)⟩,⟨Z1131,(R (R Z5174 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1949,Z6284,Z1949,Z1949⟩,⟨Z2778,(R Z7030 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u40 Z366 40),(R Z4630 u103 103),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1336,Z5477,Z1336,Z1336⟩,⟨Z2182,Z6500,Z2182,Z2182⟩,⟨Z2992,Z7272,Z2992,Z2992⟩⟩,⟨⟨Z567,(R (R Z4904 u14 14) u78 78),Z567,Z567⟩,⟨Z1445,Z5733,Z1445,Z1445⟩,⟨(R u45 Z2331 45),Z6692,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3320,(R (R Z7460 u64 64) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3773,Z7688,Z35⟩,⟨Z936,(R (R Z5104 u14 14) u78 78),Z936,Z936⟩,⟨Z1730,Z6128,Z1730,Z1730⟩,⟨(R u113 Z2604 113),Z6851,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4156 u14 14) u78 78),(R Z7826 u64 64),(R Z269 u14 14)⟩,⟨Z1174,Z5231,Z1174,Z1174⟩,⟨Z1993,(R Z6338 u80 80),Z1993,Z1993⟩,⟨Z2810,Z7092,Z2810,Z2810⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4755 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,(R Z5544 u100 100),Z1368,Z1368⟩,⟨(R u107 Z2229 107),Z6548,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u60 Z3061 60),Z7330,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z583,Z4926,Z583,Z583⟩,⟨(R u93 Z1487 93),Z5848,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6741,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3384,Z7492,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,Z7720,(R u65 Z69 65)⟩,⟨(R u24 (R u20 Z995 20) 24),(R (R Z5125 u14 14) u78 78),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R Z1791 u43 43),Z6178,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z6883 u64 64),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R Z299 u78 78),Z4198,(R Z7851 u64 64),(R Z299 u78 78)⟩,⟨(R u24 (R u20 Z1207 20) 24),Z5263,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨(R u40 Z2045 40),Z6380,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u24 Z2853 24),Z7139,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z505,Z4782,Z505,Z505⟩,⟨Z1396,Z5601,Z1396,Z1396⟩,⟨(R u60 Z2259 60),Z6586,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7404 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4974,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1504 29),Z5992,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6770,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3546,Z7525,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,Z7750,(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5148 u14 14) u78 78) u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R Z6234 u80 80),Z1832,Z1832⟩,⟨Z2752,Z6965,Z2752,Z2752⟩⟩,⟨⟨Z347,Z4406,Z347,Z347⟩,⟨Z1278,Z5427,Z1278,Z1278⟩,⟨Z2136,Z6422,Z2136,Z2136⟩,⟨(R u113 Z2933 113),Z7208,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z543,Z4833,Z543,Z543⟩,⟨(R u60 Z1420 60),(R (R Z5664 u100 100) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2314 109),Z6656,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7438 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),(R Z5021 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),Z6032,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),Z6793,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3618,Z7555,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R Z7604 u64 64),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5089 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6088,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),Z6832,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4137 u14 14) u78 78),(R Z7786 u64 64),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1142 u88 88),(R (R Z5188 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1967,(R Z6300 u80 80),Z1967,Z1967⟩,⟨Z2782,(R Z7069 u80 80),Z2782,Z2782⟩⟩,⟨⟨(R u24 Z370 24),(R (R Z4733 u14 14) u78 78),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1347,Z5512,Z1347,Z1347⟩,⟨Z2186,Z6514,Z2186,Z2186⟩,⟨(R Z2996 u124 124),(R Z7286 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z571,(R (R Z4909 u14 14) u78 78),Z571,Z571⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5757 u100 100),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2337 45),(R Z6706 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3331,(R Z7472 u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,Z7693,(R u1 Z40 1)⟩,⟨Z980,(R (R Z5108 u14 14) u78 78),Z980,Z980⟩,⟨Z1756,Z6136,Z1756,Z1756⟩,⟨(R u113 Z2614 113),Z6864,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z276,(R (R Z4162 u14 14) u78 78),Z7833,Z276⟩,⟨Z1194,(R Z5239 u103 103),Z1194,Z1194⟩,⟨(R u40 Z2033 40),(R (R Z6346 u64 64) u80 80),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z2835 u127 127),Z7101,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4759 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,Z5555,Z1380,Z1380⟩,⟨(R u107 Z2236 107),Z6556,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u60 Z3068 60),Z7356,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z593,Z4930,Z593,Z593⟩,⟨(R u93 Z1491 93),Z5960,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),(R Z6747 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3427,Z7497,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,Z7725,(R u1 Z90 1)⟩,⟨(R u20 Z999 20),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1820,Z6192,Z1820,Z1820⟩,⟨(R u49 Z2682 49),Z6922,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z310,Z4318,Z310,Z310⟩,⟨(R u24 (R u20 Z1212 20) 24),(R Z5277 u103 103),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R u40 Z2050 40),Z6388,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2868,Z7165,Z2868,Z2868⟩⟩,⟨⟨Z509,Z4804,Z509,Z509⟩,⟨Z1407,(R Z5615 u100 100),Z1407,Z1407⟩,⟨(R u107 Z2272 107),Z6596,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3195,(R Z7408 u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4986,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z6004,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2498 49),(R Z6778 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3566,Z7532,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3991,Z7754,(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z5153 u14 14) u78 78) u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1836 40),Z6242,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2763,Z6987,Z2763,Z2763⟩⟩,⟨⟨(R Z351 u103 103),Z4470,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1292 93),Z5438,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2157,Z6430,Z2157,Z2157⟩,⟨Z2946,Z7223,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z547 107),Z4850,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u20 Z1424 20),Z5675,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2318 109),Z6664,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3305,(R (R Z7443 u64 64) u80 80),Z3305,Z3305⟩⟩,⟨⟨Z783,Z5040,Z783,Z783⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6042 u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2521 113),Z6799,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3633,(R Z7565 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,Z7618,(R u65 Z26 65)⟩,⟨Z908,(R (R Z5093 u14 14) u78 78),Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6100 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),Z6841,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4144 u14 14) u78 78),(R Z7796 u64 64),(R u65 Z227 65)⟩,⟨Z1146,Z5213,Z1146,Z1146⟩,⟨(R Z1972 u104 104),(R Z6312 u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2786,(R Z7078 u80 80),Z2786,Z2786⟩⟩,⟨⟨Z380,Z4740,Z380,Z380⟩,⟨Z1354,(R Z5524 u103 103),Z1354,Z1354⟩,⟨(R u107 Z2218 107),Z6524,(R u107 Z2218 107),(R u107 Z2218 107)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7300 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z575,(R (R (R Z4913 u14 14) u78 78) u103 103),Z575,Z575⟩,⟨(R u29 Z1469 29),(R Z5772 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2360 109),(R Z6716 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3351,(R Z7477 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,Z7699,(R u1 Z44 1)⟩,⟨(R Z985 u84 84),(R (R Z5115 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1761 u100 100),Z6150,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2626,Z6870,Z2626,Z2626⟩⟩,⟨⟨Z286,(R (R Z4171 u14 14) u78 78),Z7840,Z286⟩,⟨(R Z1198 u88 88),Z5247,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2037 40),Z6358,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7121,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z459,(R (R Z4764 u14 14) u78 78),Z459,Z459⟩,⟨Z1385,(R Z5564 u103 103),Z1385,Z1385⟩,⟨(R u107 Z2240 107),(R Z6566 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7382 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z600,Z4953,Z600,Z600⟩,⟨(R u93 Z1495 93),(R Z5972 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2458 u64 64),Z6754,(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3462,Z7512,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,Z7734,(R u1 Z100 1)⟩,⟨(R u20 Z1003 20),(R (R Z5136 u14 14) u78 78),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u40 Z1824 40),Z6212,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2726 113),(R Z6939 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z325,Z4356,Z325,Z325⟩,⟨(R u24 Z1216 24),(R Z5288 u103 103),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u40 Z2056 40),(R Z6398 u64 64),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7181,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z513,Z4815,Z513,Z513⟩,⟨Z1411,Z5623,Z1411,Z1411⟩,⟨(R u45 Z2297 45),Z6632,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3204,(R Z7416 u80 80),Z3204,Z3204⟩⟩,⟨⟨Z724,(R Z5004 u103 103),Z724,Z724⟩,⟨(R u93 Z1533 93),Z6012,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),(R Z6783 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3578,Z7536,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,(R Z4020 u103 103),Z7760,Z141⟩,⟨Z1102,(R (R Z5160 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u109 Z1905 109),Z6258,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,Z6995,Z2770,Z2770⟩⟩,⟨⟨(R u24 Z356 24),(R Z4554 u100 100),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1321,(R Z5446 u103 103),Z1321,Z1321⟩,⟨Z2164,Z6440,Z2164,Z2164⟩,⟨(R u60 Z2962 60),Z7245,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u107 Z554 107),Z4872,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5698,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2322 109),Z6676,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7448 u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z787,(R (R Z5059 u14 14) u78 78),Z787,Z787⟩,⟨(R u93 Z1590 93),Z6050,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),Z6804,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3644,Z7585,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3764,(R Z7622 u64 64),(R u65 Z30 65)⟩,⟨(R Z931 u84 84),(R (R Z5098 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6114,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),Z6845,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z244,(R (R (R Z4151 u14 14) u78 78) u100 100),Z7821,Z244⟩,⟨(R u24 Z1155 24),Z5222,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1976 u104 104),(R Z6328 u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2797,Z7086,Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4747,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1358,Z5537,Z1358,Z1358⟩,⟨(R u107 Z2222 107),Z6536,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u60 Z3054 60),Z7316,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z579,(R (R Z4919 u14 14) u78 78),Z579,Z579⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5794 u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2382,Z6726,Z2382,Z2382⟩,⟨Z3372,(R (R Z7485 u64 64) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,Z7712,(R u65 Z65 65)⟩,⟨(R u20 Z991 20),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1786 u43 43),Z6164,(R Z1786 u43 43),(R Z1786 u43 43)⟩,⟨(R u20 Z2647 20),Z6876,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4182 u14 14) u78 78),(R Z7845 u64 64),(R Z295 u78 78)⟩,⟨(R u24 Z1203 24),Z5254,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u40 Z2041 40),Z6366,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u40 Z2846 40),Z7130,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z495,Z4772,Z495,Z495⟩,⟨Z1391,Z5582,Z1391,Z1391⟩,⟨Z2255,Z6578,Z2255,Z2255⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7396 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z607,Z4968,Z607,Z607⟩,⟨(R u93 Z1499 93),Z5980,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6764 u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3489,Z7519,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,Z7739,(R u1 Z104 1)⟩,⟨(R u24 (R u20 Z1007 20) 24),(R (R Z5141 u14 14) u78 78),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1828,Z6220,Z1828,Z1828⟩,⟨Z2743,(R (R Z6945 u64 64) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z332,(R Z4382 u100 100),Z332,Z332⟩,⟨(R u24 Z1221 24),Z5308,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u109 Z2115 109),Z6410,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),(R Z7199 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z536 u43 43),Z4821,(R Z536 u43 43),(R Z536 u43 43)⟩,⟨Z1416,Z5645,Z1416,Z1416⟩,⟨(R u45 Z2305 45),Z6648,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3208,(R (R Z7422 u64 64) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z750,(R Z5012 u100 100),Z750,Z750⟩,⟨(R u29 Z1555 29),Z6024,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z6788 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3596,Z7549,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4066,(R Z7767 u64 64),(R u20 Z161 20)⟩,⟨(R u24 Z1111 24),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u40 Z1936 40),Z6274,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2774,Z7017,Z2774,Z2774⟩⟩,⟨⟨(R u24 Z361 24),Z4596,(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1329,(R Z5466 u100 100),Z1329,Z1329⟩,⟨Z2176,(R Z6448 u64 64),Z2176,Z2176⟩,⟨Z2982,Z7251,Z2982,Z2982⟩⟩,⟨⟨(R u107 Z558 107),Z4887,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u60 Z1432 60),Z5720,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2326 109),Z6682,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3316 u124 124),(R Z7454 u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z797,(R (R (R Z5063 u14 14) u78 78) u100 100),Z797,Z797⟩,⟨(R u24 Z1623 24),Z6062,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2549 113),Z6809,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3675,Z7590,Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32640 ok32640)
