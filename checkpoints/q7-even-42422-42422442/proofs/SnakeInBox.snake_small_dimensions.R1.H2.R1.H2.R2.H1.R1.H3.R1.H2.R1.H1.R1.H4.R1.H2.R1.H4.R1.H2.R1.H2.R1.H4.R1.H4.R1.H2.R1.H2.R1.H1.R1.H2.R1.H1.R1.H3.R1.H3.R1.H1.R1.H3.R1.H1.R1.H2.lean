import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s32113 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 140753863868448) (lf 57349)) (node (lf 8412526040113556504708) (lf 7896026202248525037592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 8265105214304626065460) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132506789388457) (lf 675614716265152520) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 79791760605869319544422404) (lf 918821190502998046) (lf 134153572876356) (lf 79791760605869319544422404)) (node (lf 1062952877763674276) (lf 8855247890182446678046) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028331806735) (lf 8265105225299742343240) (lf 61028331806735) (lf 61028331806735)) (node (lf 7986913395) (lf 140746615816200) (lf 7986913395) (lf 7986913395))) (node (node (lf 3422740499) (lf 98966985932852) (lf 9002902928456405270596) (lf 3422740499)) (node (lf 93694038668630720082395158) (lf 7896107275837910876200) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159866687640) (lf 1130537656821645332) (lf 123159866687640) (lf 123159866687640)) (node (lf 3162371) (lf 140747420729364) (lf 3162371) (lf 3162371))) (node (node (lf 10330428900450345582600) (lf 117660831105108) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 2056371) (lf 7896017207143898185774) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 1130537659237564472) (lf 1990885) (lf 1990885)) (node (lf 3408193) (lf 1153055655092715542) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3473791) (lf 7231952429390097743908) (lf 1335443)) (node (lf 8486322024707295297670) (lf 918817892102406168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 918834384776822838) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722712109) (lf 90169080578056) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 7379454317793297612932) (lf 107213658521640) (lf 2097232) (lf 7379454317793297612932)) (node (lf 131404458745999) (lf 7527172388865490616350) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396644407632502292552) (lf 1080987063388209230) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16443654324) (lf 108861046964236) (lf 16443654324) (lf 16443654324))) (node (node (lf 12147957909) (lf 109955995140131) (lf 9076870048736472842308) (lf 12147957909)) (node (lf 1515577) (lf 783720897457799212) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 107756703186971) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 891794095449096212) (lf 3326217) (lf 3326217))) (node (node (lf 221195) (lf 7895918115857467949080) (lf 221195) (lf 221195)) (node (lf 4362592287) (lf 1080959575597252654) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 118760543928347) (lf 7047258181) (lf 7047258181)) (node (lf 3342663) (lf 13288128544) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 89620398735384) (lf 11140726822) (lf 10000375941)) (node (lf 101716168335497) (lf 756691603112132638) (lf 101716168335497) (lf 101716168335497)) (node (lf 7181279307) (lf 109956397858880) (lf 7181279307) (lf 7181279307)) (node (lf 1080994217999302828) (lf 130851011411976) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1155205) (lf 94562496806956) (lf 135256305746036) (lf 1155205)) (node (lf 64324987412517) (lf 1008893184392724510) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262509879316) (lf 118756382826504) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 135805928259798) (lf 140747018076174) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 100615582834835) (lf 123158389325888) (lf 1153055658313941062) (lf 100615582834835)) (node (lf 35737953443865) (lf 7896026213243641315372) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810637) (lf 1130534359360454692) (lf 1810637) (lf 1810637)) (node (lf 3490079) (lf 7305649325995941199894) (lf 3490079) (lf 3490079))) (node (node (lf 122058542669974) (lf 6715389545532692463640) (lf 122058542669974) (lf 122058542669974)) (node (lf 1441187619047669792) (lf 1008901980485746734) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15369543845) (lf 138004280311912) (lf 15369543845) (lf 15369543845)) (node (lf 3359063) (lf 1098979471933243424) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4765048839) (lf 1008895936929988632) (lf 1044953871946678310) (lf 4765048839)) (node (lf 11745468587) (lf 8855211861385427648542) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939107644646129676) (lf 131948912214080) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407344877742) (lf 8707745983091911983112) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11745222795) (lf 900815593925050414) (lf 1062950674377605176) (lf 11745222795)) (node (lf 103915996881045) (lf 8264952085320225423400) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 1130537656284774412) (lf 135804250415303) (lf 135804250415303)) (node (lf 208914994790492) (lf 1062927584633421838) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 7896026205551489900690) (lf 963882481382768716) (lf 1099005866923688040) (lf 7896026205551489900690)) (node (lf 499755) (lf 7896125292435443646508) (lf 499755) (lf 499755)) (node (lf 1585320401457348688) (lf 16845946950) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457325) (lf 8707691947592964833302) (lf 3457325) (lf 3457325))) (node (node (lf 29140078370853) (lf 7895990173451506008088) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 1080962874132135988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 140754334679156) (lf 16577847527) (lf 16577847527)) (node (lf 3162467) (lf 14496170016) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 8707610890496253411364) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 918817891968090136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 918834384642506806) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461608) (lf 9002686722688942260232) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11342520455) (lf 86867056287774) (lf 14497136710) (lf 11342520455)) (node (lf 1433647) (lf 819741998834958366) (lf 1433647) (lf 1433647)) (node (lf 100948774286038799349235726) (lf 1008918473160114252) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880275) (lf 8707908112678497615880) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 963877534721294388) (lf 1044942872669454404) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 8265060171711282511912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778333) (lf 16845553686) (lf 778333) (lf 778333)) (node (lf 3326211) (lf 107762072190996) (lf 3326211) (lf 3326211))) (node (node (lf 101715094462601) (lf 1080987063388209187) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575925) (lf 7527091332868290822190) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 1130512371275055172) (lf 1990887) (lf 1990887)) (node (lf 3522881) (lf 882795691481792544) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 711652308504789016) (lf 7305793448880598712356) (lf 1409359877)) (node (lf 57727112241189) (lf 8855355973274968883224) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 8855355989767643299894) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722466349) (lf 9002749773083725561864) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476787339) (lf 918841537642201128) (lf 16510550134) (lf 11476787339)) (node (lf 1071961176664260750) (lf 8265042151815214858270) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 138005084799003) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 17181016076) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 112161125400640) (lf 1044943972181082182) (lf 1237015)) (node (lf 3825655861) (lf 8264925065921484406828) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 16844980256) (lf 2056403) (lf 2056403)) (node (lf 3260687) (lf 1153051256911921172) (lf 3260687) (lf 3260687))) (node (node (lf 14765162636) (lf 6641584554839210524696) (lf 14765162636) (lf 14765162636)) (node (lf 516151) (lf 7896107279136445759534) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 1130534361642156102) (lf 7852564549) (lf 7852564549)) (node (lf 3490125) (lf 15838576672) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221666949) (lf 900827138058944536) (lf 130853024677926) (lf 13221666949)) (node (lf 128105521160357) (lf 756691604454309918) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758980235) (lf 1080973869248479296) (lf 13758980235) (lf 13758980235)) (node (lf 62129856700463) (lf 7231952413996934955016) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1679501) (lf 918828887084392492) (lf 882806687403638840) (lf 1679501)) (node (lf 64324987297813) (lf 8855446048566051340318) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1130534357481406472) (lf 1761367) (lf 1761367)) (node (lf 135805122822326) (lf 101164599672846) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 118208171548823) (lf 109964249645128) (lf 130856380121168) (lf 118208171548823)) (node (lf 101717107974313) (lf 918828887084367916) (lf 101717107974313) (lf 101717107974313)) (node (lf 794719) (lf 1130504672680280102) (lf 794719) (lf 794719)) (node (lf 3195173) (lf 101165136543766) (lf 3195173) (lf 3195173))) (node (node (lf 53328528793625) (lf 774702704026288152) (lf 53328528793625) (lf 53328528793625)) (node (lf 614467) (lf 819754092523339828) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 138005219836022) (lf 7047274567) (lf 7047274567)) (node (lf 3359067) (lf 118760409694240) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355786375) (lf 756694358199435294) (lf 12348686392) (lf 13355786375)) (node (lf 15772016811) (lf 783713201815928862) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629957) (lf 918844280381472840) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856913489) (lf 891787498379329544) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 96217938911371) (lf 963877534318641198) (lf 140749837041720) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 7896026211044618059816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 1130512367651176462) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711431637323710524) (lf 1153051256509267982) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 18143619768341) (lf 1008918473160097859) (lf 140753864687732) (lf 18143619768341)) (node (lf 516123) (lf 963864884029276204) (lf 516123) (lf 516123)) (node (lf 1585320401323032608) (lf 16846258284) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3375413) (lf 882787995705966614) (lf 3375413) (lf 3375413))) (node (node (lf 88255274378863047984037892) (lf 7379508360984463310872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 918844288368394372) (lf 8265042163909842763828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781927) (lf 6789068426640514777096) (lf 16577781927) (lf 16577781927)) (node (lf 3178857) (lf 134148203872288) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 11006509092) (lf 1597573)) (node (lf 127005338443943) (lf 1008889885857677336) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874311) (lf 1008906378532094006) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 882780298318970888) (lf 7449976939) (lf 7449976939))) (node (node (lf 11342520453) (lf 1008895937332641822) (lf 134153707094086) (lf 11342520453)) (node (lf 11142112669538808283150) (lf 8855256897381701435422) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62127843434573) (lf 1080976068271833164) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852679221) (lf 1153051256106614792) (lf 7852679221) (lf 7852679221))) (node (node (lf 46732801122323) (lf 100066497396790) (lf 1044953873959944260) (lf 46732801122323)) (node (lf 135802102669463) (lf 1008898681950814248) (lf 135802102669463) (lf 135802102669463)) (node (lf 778315) (lf 1130534358420930582) (lf 778315) (lf 778315)) (node (lf 3482023) (lf 129752305074196) (lf 3482023) (lf 3482023))) (node (node (lf 119307280490633) (lf 6420178589958019465240) (lf 119307280490633) (lf 119307280490633)) (node (lf 499765) (lf 8264961095818015064110) (lf 499765) (lf 499765)) (node (lf 1925315) (lf 1130531062973005892) (lf 1925315) (lf 1925315)) (node (lf 3227973) (lf 1071946878649925664) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 774708756306296856) (lf 972886382169604132) (lf 4630618117)) (node (lf 31338833158153) (lf 1080947480969461784) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906121) (lf 1080963973643878454) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057823949) (lf 8707610875103090622472) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 42334217674763) (lf 107213658685480) (lf 134155988795496) (lf 42334217674763)) (node (lf 3691421747) (lf 7896125284738862252062) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 9127026696) (lf 14430134419) (lf 14430134419)) (node (lf 974935) (lf 8707754992490189996044) (lf 974935) (lf 974935))) (node (node (lf 47832447000599) (lf 10939433024) (lf 140750776565830) (lf 47832447000599)) (node (lf 3825655849) (lf 810742496161595436) (lf 3825655849) (lf 3825655849)) (node (lf 6510321749) (lf 130849265942555) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 891795194289324054) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 7527028270378879615000) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 918829987132964910) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 16846094416) (lf 16443580645) (lf 16443580645)) (node (lf 3211601) (lf 2097184) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1543577607) (lf 83568118751256) (lf 7305739406784581795878) (lf 1543577607)) (node (lf 1044936279962468516) (lf 6715389548831227346974) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551710789) (lf 1008918473160097856) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449731119) (lf 8560117987306438590472) (lf 7449731119) (lf 7449731119))) (node (node (lf 13758734477) (lf 963864889196724268) (lf 891813886658396216) (lf 13758734477)) (node (lf 93091568025198314593222676) (lf 8264916056523206393896) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 140754333794312) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986815033) (lf 135249460641806) (lf 7986815033) (lf 7986815033))) (node (node (lf 100615985488019) (lf 1008916278633300040) (lf 1099005860212703312) (lf 100615985488019)) (node (lf 833265998702641304) (lf 1008900880973955116) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6376054815) (lf 1130531060959739942) (lf 6376054815) (lf 6376054815)) (node (lf 3162407) (lf 14496743446) (lf 3162407) (lf 3162407))) (node (node (lf 1297089471455674392) (lf 8855211858086892765208) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 1663171) (lf 8264961099116549947444) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 1130537662458789992) (lf 7449927719) (lf 7449927719)) (node (lf 3539291) (lf 1098986069003108384) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11208417415) (lf 810737553727979550) (lf 134152767569976) (lf 11208417415)) (node (lf 11068532865973856059428) (lf 8855220868584682405918) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 990904631520952460) (lf 8855355999663247949896) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192107241) (lf 9002902895471056437256) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9530605704) (lf 98960543318068) (lf 1108004267937939512) (lf 9530605704)) (node (lf 1499191) (lf 92364211748904) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 1130494775867523092) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014103650366) (lf 8781325800401094754324) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 31338296188951) (lf 5637783619) (lf 1153052362060709992) (lf 31338296188951)) (node (lf 1564861) (lf 1080958476085788716) (lf 1564861) (lf 1564861)) (node (lf 1153045214564942040) (lf 16846340214) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359031) (lf 8707754997987748134934) (lf 3359031) (lf 3359031))) (node (node (lf 99517145063557) (lf 7896017195049270280216) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 8265060178308352278580) (lf 1630279) (lf 1630279)) (node (lf 7584161865) (lf 972858892499451912) (lf 7584161865) (lf 7584161865)) (node (lf 3457387) (lf 134154915053600) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 130852890460196) (lf 1597575)) (node (lf 127005875364007) (lf 900803493995544600) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 900819986669961270) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 1062924286098145288) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342651529) (lf 783718705078321192) (lf 15838576720) (lf 11342651529)) (node (lf 96218744414351) (lf 86867056263198) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 117653516222542) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852433461) (lf 140746883858444) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268876947) (lf 100061195821110) (lf 9003056050843736145988) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 8265105207707556298792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 137999849668640) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 8707691946493453205524) (lf 3211529) (lf 3211529))) (node (node (lf 972861642219094152) (lf 7379409281792660979736) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548461) (lf 95662746632238) (lf 1548461) (lf 1548461)) (node (lf 8929278100447367282850) (lf 1130538759554515012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162439) (lf 11140382752) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 810737553325326360) (lf 8707908128071660404772) (lf 9463472261)) (node (lf 10920724715757726105608) (lf 8265105198911463276568) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1044953874296258696) (lf 8265105215404137693238) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080994218402152620) (lf 9127460872) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11610988683) (lf 783720897659125804) (lf 135255768875116) (lf 11610988683)) (node (lf 16308936883) (lf 963857187447881758) (lf 16308936883) (lf 16308936883)) (node (lf 46734814781461) (lf 1130511267736879112) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896951) (lf 1153002877996924942) (lf 7986896951) (lf 7986896951))) (node (node (lf 84023517546408279848181778) (lf 117653516083264) (lf 9003056051943247773766) (lf 84023517546408279848181778)) (node (lf 4362543157) (lf 8855247897879028072492) (lf 4362543157) (lf 4362543157)) (node (lf 761941) (lf 17181925408) (lf 761941) (lf 761941)) (node (lf 3490073) (lf 1098960780235374614) (lf 3490073) (lf 3490073))) (node (node (lf 86441664369572064459407374) (lf 8264898033328603856920) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11806208975238779568160) (lf 95663149400110) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676933) (lf 138004682096720) (lf 15906676933) (lf 15906676933)) (node (lf 3391829) (lf 118759604289568) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2617368583) (lf 963859940656201752) (lf 118758396526630) (lf 2617368583)) (node (lf 1044936279962452104) (lf 774706002561171486) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928551661581) (lf 123151745400896) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080995317913796782) (lf 7305793433487435923464) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 43433863667727) (lf 1008913530458210348) (lf 9002902921859335503928) (lf 43433863667727)) (node (lf 103916265447589) (lf 810740296198815784) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748167) (lf 16845471756) (lf 119311441748167) (lf 119311441748167)) (node (lf 206715971502136) (lf 972878684111699982) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 118208171532423) (lf 112155421147203) (lf 1108016358136594512) (lf 118208171532423)) (node (lf 101717040758936) (lf 7896107278036934131756) (lf 101717040758936) (lf 101717040758936)) (node (lf 15101321431) (lf 1130538757541249062) (lf 15101321431) (lf 15101321431)) (node (lf 3326247) (lf 17181098006) (lf 3326247) (lf 3326247))) (node (node (lf 1368227) (lf 7379481339386699038744) (lf 1368227) (lf 1368227)) (node (lf 55531042086981) (lf 98961281515572) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040927463) (lf 1130537662861443182) (lf 16040927463) (lf 16040927463)) (node (lf 3440993) (lf 118760543928352) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40134926082057) (lf 89620801388574) (lf 14497120324) (lf 40134926082057)) (node (lf 130303739125925) (lf 810734799580200990) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523139655) (lf 1080973869248528456) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507124990184) (lf 1044909887320621064) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1163400) (lf 918833290969448500) (lf 891820483728162884) (lf 1163400)) (node (lf 65424767508503) (lf 1080956277062369320) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441666201) (lf 137998642053140) (lf 119311441666201) (lf 119311441666201)) (node (lf 2105568) (lf 891794094777696276) (lf 2105568) (lf 2105568))) (node (node (lf 31337759285257) (lf 123158389325902) (lf 1153056760509939822) (lf 31337759285257)) (node (lf 1564851) (lf 6715425586424339398702) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 138001057972280) (lf 843877) (lf 843877)) (node (lf 3473723) (lf 1071975468637208598) (lf 3473723) (lf 3473723))) (node (node (lf 6641602578041397330052) (lf 7379517368183718068248) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 1008905279020580916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 82472499068936) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457393) (lf 1071986461069115424) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 90119) (lf 3424633) (lf 140753998102560) (lf 90119)) (node (lf 1368103) (lf 8264961083723387158552) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 8855401024664405458996) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108474212521) (lf 8559964864919107715080) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9740205152083657170950) (lf 918841536971112478) (lf 135253084520516) (lf 9740205152083657170950)) (node (lf 1062944631225090188) (lf 819741997895434270) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197556295) (lf 8855401035659521736776) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 1044953869933412360) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570224147) (lf 98961684193332) (lf 9076689904751377694788) (lf 5570224147)) (node (lf 93696104730989123407855654) (lf 8265042157312772997160) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311374549144) (lf 140754333892628) (lf 119311374549144) (lf 119311374549144)) (node (lf 3187075) (lf 90169885884436) (lf 3187075) (lf 3187075))) (node (node (lf 84122774184073) (lf 123151745450051) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056363) (lf 8264952088618760306734) (lf 2056363) (lf 2056363)) (node (lf 1876163) (lf 1130538758749208632) (lf 1876163) (lf 1876163)) (node (lf 3440961) (lf 1153056754604359702) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3506559) (lf 7305739405685070168100) (lf 1597587)) (node (lf 1384489) (lf 918817892505059352) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 918834385179476022) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194661) (lf 7305649318299359805448) (lf 7584194661) (lf 7584194661))) (node (node (lf 80396297311661228071944203) (lf 900812295390167080) (lf 15571026024) (lf 80396297311661228071944203)) (node (lf 855780147877691534) (lf 900806792127774750) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716465226540220488) (lf 1080981565829988436) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 134706416615604) (lf 9395896332) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 99516071190661) (lf 109955995164736) (lf 1153055658179723332) (lf 99516071190661)) (node (lf 35737953558581) (lf 7527055302971760164908) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 138001863180320) (lf 1827019) (lf 1827019)) (node (lf 3522827) (lf 1062930883168305172) (lf 3522827) (lf 3522827))) (node (node (lf 12684796045) (lf 8264852997332330070040) (lf 12684796045) (lf 12684796045)) (node (lf 532543) (lf 7527172397661583638574) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 138003206422598) (lf 7047258149) (lf 7047258149)) (node (lf 3391821) (lf 655392) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074117765) (lf 107212584779800) (lf 14496874534) (lf 11074117765)) (node (lf 128105521160359) (lf 7379454321087469649950) (lf 128105521160359) (lf 128105521160359)) (node (lf 5167996939) (lf 109956800512064) (lf 5167996939) (lf 5167996939)) (node (lf 1957999) (lf 134149546344456) (lf 1957999) (lf 1957999))) (node (node (lf 11610988677) (lf 107213926957100) (lf 17181868148) (lf 11610988677)) (node (lf 31339638464533) (lf 1080950779504394270) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308434414017740820) (lf 138003205914632) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 135805928259766) (lf 90169483231246) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118207768879251) (lf 131954482479168) (lf 1153056757825585222) (lf 118207768879251)) (node (lf 4362543145) (lf 8264961094718503436332) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 1130537657895387172) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 9002749780780306956310) (lf 3244321) (lf 3244321))) (node (node (lf 122058542669966) (lf 774702703086764056) (lf 122058542669966) (lf 122058542669966)) (node (lf 1441187618913452064) (lf 1080959575597416494) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1892455) (lf 138004548747372) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 140749836845088) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9597689991) (lf 1008889885857701912) (lf 8707908129171172032550) (lf 9597689991)) (node (lf 11611234443) (lf 6641611579735509680158) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 1008923970718318656) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974385) (lf 9002893888271801679880) (lf 1974385) (lf 1974385))) (node (node (lf 10671480967) (lf 900827139535339566) (lf 1071957873766563896) (lf 10671480967)) (node (lf 134702322458773) (lf 819747495453573160) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 1130538755796418572) (lf 119311441649815) (lf 119311441649815)) (node (lf 208914994790460) (lf 1071934784022380558) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 7896026202252887867526) (lf 963882476215304259) (lf 1108013066178445416) (lf 7896026202252887867526)) (node (lf 499739) (lf 8265060173910305767468) (lf 499739) (lf 499739)) (node (lf 1585320401457348640) (lf 2056272) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3506477) (lf 8781478923887937257494) (lf 3506477) (lf 3506477))) (node (node (lf 29140078338053) (lf 8264925054926368129048) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115943859833552900) (lf 900818886755680308) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 140754334695542) (lf 16040911047) (lf 16040911047)) (node (lf 3195235) (lf 127550328799264) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 101166076067876) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 83568118726680) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 100060793143350) (lf 44535120453701) (lf 44535120453701)) (node (lf 1049465172316979368) (lf 9076473698983914684424) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13490004103) (lf 107212987596830) (lf 127556637229126) (lf 13490004103)) (node (lf 25841409253391) (lf 819741999237611550) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465358) (lf 1080976068271784012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 1153049057083326472) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 1008905283517022260) (lf 1062957271447371844) (lf 14161207443)) (node (lf 135802505339063) (lf 8855355982071061905448) (lf 135802505339063) (lf 135802505339063)) (node (lf 761939) (lf 1130504671606538262) (lf 761939) (lf 761939)) (node (lf 3350935) (lf 108861583835156) (lf 3350935) (lf 3350935))) (node (node (lf 119307280507017) (lf 1080987066810892384) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575917) (lf 819750794927980590) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 138001863278660) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 891802890870751264) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 878288798956634136) (lf 972885282657959972) (lf 2483101701)) (node (lf 31338833174537) (lf 83568521494552) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906181) (lf 100061195911222) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315497005) (lf 91268592222216) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624270987) (lf 92369916117032) (lf 2097368) (lf 13624270987)) (node (lf 1071961176664227982) (lf 8855337962174994251806) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 1130484879457419272) (lf 5839167571) (lf 5839167571)) (node (lf 974963) (lf 9002839847275296391180) (lf 974963) (lf 974963))) (node (node (lf 17044108140551) (lf 112155286855744) (lf 1062958370958999622) (lf 17044108140551)) (node (lf 35737953558569) (lf 810742495222071340) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056395) (lf 14495776795) (lf 2056395) (lf 2056395)) (node (lf 3195157) (lf 1153055654958497812) (lf 3195157) (lf 3195157))) (node (node (lf 14765490324) (lf 6715371531134182948888) (lf 14765490324) (lf 14765490324)) (node (lf 4228243487) (lf 8265042160611307880494) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 1130537660177088582) (lf 7852564517) (lf 7852564517)) (node (lf 3359055) (lf 15972810784) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221798021) (lf 918823944382414872) (lf 134151559610406) (lf 13221798021)) (node (lf 128104447385737) (lf 7895963155152276619294) (lf 128104447385737) (lf 128104447385737)) (node (lf 1053954476615417994) (lf 112155421147200) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960527) (lf 7305739390291907379208) (lf 7449960527) (lf 7449960527))) (node (node (lf 13758734477) (lf 918841537910636588) (lf 8560172056890246201400) (lf 13758734477)) (node (lf 93091568025198314593337380) (lf 774711499179786280) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003847) (lf 1098953083653939208) (lf 65426781003847) (lf 65426781003847)) (node (lf 1112522164304265398) (lf 108861181181966) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615582834823) (lf 109956800512067) (lf 134154915053648) (lf 100615582834823)) (node (lf 101717107974297) (lf 94563235004460) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338079) (lf 1130511269750145062) (lf 6510338079) (lf 6510338079)) (node (lf 3260709) (lf 107762206408726) (lf 3260709) (lf 3260709))) (node (node (lf 53330676293663) (lf 774702704428941336) (lf 53330676293663) (lf 53330676293663)) (node (lf 680003) (lf 7379517383576880857140) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 17181925592) (lf 7047274535) (lf 7047274535)) (node (lf 3391835) (lf 1044942872669356064) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10134610055) (lf 878294296917508126) (lf 127555697705016) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 783713202218582046) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793800333) (lf 918844280784126024) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722695761) (lf 972886380290555912) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 96217938911367) (lf 1008901980485607470) (lf 1044953873154637880) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 8264961092519480180776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 137998239399950) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014640652382) (lf 6789077440436839301140) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 13745439023113) (lf 1008918479804039244) (lf 140753998905462) (lf 13745439023113)) (node (lf 417835) (lf 1008900880974069804) (lf 417835) (lf 417835)) (node (lf 141302345490649) (lf 16846274670) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391797) (lf 8560172038198548529174) (lf 3391797) (lf 3391797))) (node (node (lf 88255274414891845003001860) (lf 7527082313574408159256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 918833285265195060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 7231790284410349322248) (lf 15503777959) (lf 15503777959)) (node (lf 3211625) (lf 17180524576) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 14496858148) (lf 1138823)) (node (lf 100616656707719) (lf 1080947480969347096) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120453641) (lf 1080963973643763766) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355938164705535279146) (lf 74772159660040) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 13490004101) (lf 1008893184392585246) (lf 17181491270) (lf 13490004101)) (node (lf 11142328850567594852390) (lf 900806791725056030) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53331750412361) (lf 8265105227498765598796) (lf 53331750412361) (lf 53331750412361)) (node (lf 958565) (lf 9076870015751124008968) (lf 958565) (lf 958565))) (node (node (lf 46732801155093) (lf 900827140072210486) (lf 1062968272469459012) (lf 46732801155093)) (node (lf 135801968320663) (lf 1080956277062484008) (lf 135801968320663) (lf 135801968320663)) (node (lf 778267) (lf 1130537656955863062) (lf 778267) (lf 778267)) (node (lf 3547567) (lf 130851816718356) (lf 3547567) (lf 3547567))) (node (node (lf 119309428007061) (lf 6641539518842936737816) (lf 119309428007061) (lf 119309428007061)) (node (lf 499757) (lf 8855256906177794457646) (lf 499757) (lf 499757)) (node (lf 1925283) (lf 1130533261996294212) (lf 1925283) (lf 1925283)) (node (lf 3260741) (lf 1098968476816801824) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483200005) (lf 774702703288090648) (lf 8560181053094384680996) (lf 2483200005)) (node (lf 57728185999397) (lf 963853888913047576) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044953874296258756) (lf 963870381587464246) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057823917) (lf 101164197019656) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 42334217674757) (lf 963862690173468712) (lf 17181769832) (lf 42334217674757)) (node (lf 7717953587) (lf 8265060166213724373022) (lf 7717953587) (lf 7717953587)) (node (lf 16309182611) (lf 16845438984) (lf 16309182611) (lf 16309182611)) (node (lf 974903) (lf 1098997065730392076) (lf 974903) (lf 974903))) (node (node (lf 47830836371463) (lf 5637693504) (lf 1044953874094161990) (lf 47830836371463)) (node (lf 3825655833) (lf 810742496564248620) (lf 3825655833) (lf 3825655833)) (node (lf 6510321741) (lf 138004682096672) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 118757322391574) (lf 3293463) (lf 3293463))) (node (node (lf 18144022421519) (lf 756688305516773400) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819292319) (lf 7896125293534955274286) (lf 12819292319) (lf 12819292319)) (node (lf 15638241477) (lf 138004279394384) (lf 15638241477) (lf 15638241477)) (node (lf 3244369) (lf 882806686598234144) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2617319431) (lf 107212584894488) (lf 828753596270444582) (lf 2617319431)) (node (lf 1044928033423917192) (lf 774706001621647390) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162629) (lf 1080976068271767616) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192090799) (lf 8707691939896383438856) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1171471) (lf 963864884029186092) (lf 972886383511781432) (lf 1171471)) (node (lf 101716973740197) (lf 8855211866882985787432) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248672326) (lf 1130484879725854732) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7852597305) (lf 17181032462) (lf 7852597305) (lf 7852597305))) (node (node (lf 118208171532435) (lf 1008916280780783688) (lf 140753058463824) (lf 118208171532435)) (node (lf 101717040857256) (lf 1080958476085624876) (lf 101717040857256) (lf 101717040857256)) (node (lf 778319) (lf 1130533259983028262) (lf 778319) (lf 778319)) (node (lf 3211559) (lf 130851950936086) (lf 3211559) (lf 3211559))) (node (node (lf 303139) (lf 6641611576436974796824) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 8855256909476329340980) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 1130538761970434152) (lf 7986798663) (lf 7986798663)) (node (lf 3318163) (lf 1107993268392067104) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 810734798842003486) (lf 17181376568) (lf 13355901063)) (node (lf 11068532865973856059404) (lf 810734798640676894) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1062962225558880396) (lf 109956800561224) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419363565) (lf 9076689871766028861448) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9530605704) (lf 107214463828020) (lf 9003056044246666379320) (lf 9530605704)) (node (lf 31339772796967) (lf 92364614402088) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 16845537300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720439936224313406) (lf 9002686729286012026900) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 31337759301641) (lf 13086916686) (lf 1153055660595642472) (lf 31337759301641)) (node (lf 1548467) (lf 8265105209906579554348) (lf 1548467) (lf 1548467)) (node (lf 140752589668572) (lf 2097403) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424567) (lf 8781541974282720559126) (lf 3424567) (lf 3424567))) (node (node (lf 125906229469349) (lf 8264952076524132401176) (lf 125906229469349) (lf 125906229469349)) (node (lf 47834058006599) (lf 8855355988668131672116) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584161833) (lf 8707529810309797806088) (lf 7584161833) (lf 7584161833)) (node (lf 3285391) (lf 135254426697760) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 134151425392676) (lf 1204363)) (node (lf 6715398561535624495238) (lf 7896107267041817853976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259970569) (lf 7896107283534492270646) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 1071931485487104008) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490135177) (lf 810740302842593320) (lf 15972810832) (lf 13490135177)) (node (lf 131403384971407) (lf 963857187447767070) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843418185) (lf 123151745450062) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852433461) (lf 90169349013516) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190675) (lf 963877534855512118) (lf 1153049061109858372) (lf 99516071190675)) (node (lf 9076626847213796245654) (lf 8855401018067335692328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 262171) (lf 1810643) (lf 1810643)) (node (lf 3227913) (lf 7305793440084505690132) (lf 3227913) (lf 3227913))) (node (node (lf 972878684850667656) (lf 7526983234382605828120) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564735) (lf 95663149285422) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 140750642249755) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 140748628738080) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 810731500307120152) (lf 101166210285606) (lf 10000343173)) (node (lf 10920940896786378440712) (lf 8855401009271242670104) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1044953874296242312) (lf 8855401025763917086774) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8855504637150434525356) (lf 14496628744) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758472331) (lf 810742501865848876) (lf 17181802604) (lf 13758472331)) (node (lf 12282388627) (lf 1008893184392675358) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 891787497707888648) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 675618014800035854) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 117660831105088) (lf 1153049061244076102) (lf 84023517546404981246148614)) (node (lf 31339638497305) (lf 819749694476828716) (lf 31339638497305) (lf 31339638497305)) (node (lf 761933) (lf 16845668388) (lf 761933) (lf 761933)) (node (lf 3359007) (lf 140747554947094) (lf 3359007) (lf 3359007))) (node (node (lf 105014031999119) (lf 8855193843688383250456) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047702584) (lf 963865983540903982) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 138005084799056) (lf 15906676901) (lf 15906676901)) (node (lf 3424597) (lf 1044936275599491104) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4764852231) (lf 963853888912908312) (lf 1062940778772955174) (lf 4764852231)) (node (lf 1400875) (lf 774706002963824670) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 131948912164928) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080995317913796782) (lf 882780299124572168) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9961448981879698046982) (lf 1080958479508570156) (lf 9076689898154307928120) (lf 9961448981879698046982)) (node (lf 101716973625493) (lf 7379508369780556333096) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 1130504670935449612) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056435) (lf 8781478919489890746382) (lf 2056435) (lf 2056435))) (node (node (lf 118209782210711) (lf 112163272900684) (lf 140753461166160) (lf 118209782210711)) (node (lf 101716906541208) (lf 8265042159511796252716) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101321375) (lf 140754334040102) (lf 15101321375) (lf 15101321375)) (node (lf 3424553) (lf 7305739397988488773654) (lf 3424553) (lf 3424553))) (node (node (lf 1400995) (lf 7527055291976643887128) (lf 1400995) (lf 1400995)) (node (lf 46734412128261) (lf 98961684168756) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577798375) (lf 1130538762373087342) (lf 16577798375) (lf 16577798375)) (node (lf 3490145) (lf 1044943972181000224) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740061028098481635332) (lf 86865915412510) (lf 127556503011396) (lf 9740061028098481635332)) (node (lf 130304812884133) (lf 810734799982854174) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232238784583) (lf 963880277192114248) (lf 52232238784583) (lf 52232238784583)) (node (lf 140753663541484) (lf 1062924286098538504) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1147016) (lf 918833285130903604) (lf 972886384317087812) (lf 1147016)) (node (lf 30239992635415) (lf 7527172394363048755240) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622395033) (lf 1130531059751780372) (lf 123709622395033) (lf 123709622395033)) (node (lf 17248944352) (lf 118757188173844) (lf 17248944352) (lf 17248944352))) (node (node (lf 31338296188937) (lf 131954482479182) (lf 1153056760912593012) (lf 31338296188937)) (node (lf 1564843) (lf 810743594733699118) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 1130531062167699512) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522875) (lf 1108004265656238102) (lf 3522875) (lf 3522875))) (node (node (lf 8412526040113757855906) (lf 7527091320773662916632) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821735768159698950) (lf 963869282075836468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789404841) (lf 6789077433839769534472) (lf 132506789404841) (lf 132506789404841)) (node (lf 3482023) (lf 1099008059235991584) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 91270471270436) (lf 155655)) (node (lf 30239724216359) (lf 8855256894083166552088) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 8855446060660679245876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789159081) (lf 8707538817509052563464) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9740205152083657170948) (lf 107212987547678) (lf 17181474884) (lf 9740205152083657170948)) (node (lf 1062952877763674252) (lf 7379517371482252951582) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197523471) (lf 8855446071655795523656) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662547) (lf 1062968268442927112) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 107214463991860) (lf 1153030369411907652) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 918826688195428392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008925627905540248) (lf 137998775877654) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260675) (lf 7305649324896429572116) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462613) (lf 123158389325908) (lf 101715094462613) (lf 101715094462613)) (node (lf 1126004373065187498) (lf 819750793988456494) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1876131) (lf 140754334187576) (lf 1876131) (lf 1876131)) (node (lf 3473729) (lf 11006148640) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 972878685588095012) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 7896125281440327368728) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906183) (lf 7896125297933001785398) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584194637) (lf 972867688592605192) (lf 7584194637) (lf 7584194637))) (node (node (lf 9597722763) (lf 918826688060915747) (lf 15973679214) (lf 9597722763)) (node (lf 1071961176664260774) (lf 900806792530427934) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716473473078771784) (lf 1080987063388209236) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 134706416615604) (lf 129751768203276) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12147925125) (lf 109964249595968) (lf 1153056757691367492) (lf 12147925125)) (node (lf 31339772813353) (lf 783720898799976492) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056415) (lf 108856349032475) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 1062968269248233492) (lf 3195149) (lf 3195149))) (node (node (lf 14832279693) (lf 8855148807692109463576) (lf 14832279693) (lf 14832279693)) (node (lf 4228309039) (lf 900815588220796974) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 1130531063107223622) (lf 7315693637) (lf 7315693637)) (node (lf 3440973) (lf 1769504) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221601413) (lf 900803493189935128) (lf 127554489745446) (lf 13221601413)) (node (lf 128104447402121) (lf 7527028273677414498334) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302214667) (lf 963880277192015936) (lf 5302214667) (lf 5302214667)) (node (lf 7584211023) (lf 135249057988616) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758472325) (lf 900827139401121836) (lf 17181884534) (lf 13758472325)) (node (lf 64325255864357) (lf 8265105202209998159902) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726246480931749908) (lf 1130531058946473992) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135805928128694) (lf 7231862345302922264590) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 87421443301511) (lf 918844288233209928) (lf 127557845188688) (lf 87421443301511)) (node (lf 4362543129) (lf 8855256905078282829868) (lf 4362543129) (lf 4362543129)) (node (lf 6510338135) (lf 140754334023716) (lf 6510338135) (lf 6510338135)) (node (lf 3277089) (lf 91269531746326) (lf 3277089) (lf 3277089))) (node (node (lf 999903581552427150) (lf 7379472332187444281368) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 565315) (lf 8855401021365870575662) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 138004682965102) (lf 7449944167) (lf 7449944167)) (node (lf 3424599) (lf 891820483057057824) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10134560903) (lf 1008913529116033048) (lf 107764488110136) (lf 10134560903)) (node (lf 15772000427) (lf 783713200876404766) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 1080981565829988416) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946281) (lf 9076680864566774104072) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 918829986596020270) (lf 1098979471933440056) (lf 11745222791)) (node (lf 6936804533563976614036) (lf 7379517376979811090472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 140754333827084) (lf 135804250415255) (lf 135804250415255)) (node (lf 208914994659388) (lf 1098956382189256718) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 7896026205551489900678) (lf 963882483530252364) (lf 1099008065946943596) (lf 7896026205551489900678)) (node (lf 516147) (lf 8855355984270085161004) (lf 516147) (lf 516147)) (node (lf 12986944728738600452128) (lf 2056408) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359023) (lf 9002839852772854530070) (lf 3359023) (lf 3359023))) (node (node (lf 55528894341157) (lf 6715425574329711493144) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 900818887158333492) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 8707493781512778776584) (lf 16040911015) (lf 16040911015)) (node (lf 3309923) (lf 129749620490272) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 107763145932836) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 83568521379864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 100061195796534) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110232232) (lf 9127067656) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 92919001325703) (lf 963857187447791646) (lf 129755660517446) (lf 92919001325703)) (node (lf 61026049810471) (lf 7896026205547059920926) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523156041) (lf 963882476215369804) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 8781713103371979554824) (lf 2007157) (lf 2007157))) (node (node (lf 945853788350218387) (lf 1008905279020490804) (lf 1098986069003206724) (lf 945853788350218387)) (node (lf 101717107859607) (lf 92364614516776) (lf 101717107859607) (lf 101717107859607)) (node (lf 761883) (lf 1130511268676403222) (lf 761883) (lf 761883)) (node (lf 3416479) (lf 9932767252) (lf 3416479) (lf 3416479))) (node (node (lf 119309428007063) (lf 6198817661073102192664) (lf 119309428007063) (lf 119309428007063)) (node (lf 532541) (lf 819750795330633774) (lf 532541) (lf 532541)) (node (lf 1892515) (lf 118760409694235) (lf 1892515) (lf 1892515)) (node (lf 3178821) (lf 118758261948448) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 756694357796782104) (lf 8560172045895129923620) (lf 4630585349)) (node (lf 57728185999399) (lf 963853888912998424) (lf 57728185999399) (lf 57728185999399)) (node (lf 119310502109321) (lf 963870381587415094) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873101) (lf 7305658325498614562824) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 909820592747806859) (lf 107213658636328) (lf 129757942218856) (lf 909820592747806859)) (node (lf 8781505959233624260750) (lf 918821190637289502) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7718215763) (lf 137997836353544) (lf 7718215763) (lf 7718215763)) (node (lf 7986896983) (lf 1153022669072302092) (lf 7986896983) (lf 7986896983))) (node (node (lf 30238650343447) (lf 112163272884288) (lf 1098987168514834502) (lf 30238650343447)) (node (lf 35737953558553) (lf 7379508371979579588652) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126021967398977738) (lf 138004279394336) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3277077) (lf 10066591766) (lf 3277077) (lf 3277077))) (node (node (lf 14765490316) (lf 756688304577249304) (lf 14765490316) (lf 14765490316)) (node (lf 516143) (lf 8855337970971087274030) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 1130538759688732742) (lf 6778560549) (lf 6778560549)) (node (lf 3457359) (lf 16375513120) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 918817891968114712) (lf 135251071254566) (lf 1105927)) (node (lf 128105521160329) (lf 8264898036627138740254) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679437) (lf 112155823800384) (lf 1679437) (lf 1679437)) (node (lf 7449960495) (lf 828737103596027912) (lf 7449960495) (lf 7449960495))) (node (node (lf 11610988677) (lf 94563235029036) (lf 9002893914660080746552) (lf 11610988677)) (node (lf 93091568025198314593337364) (lf 7379472340983537303592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 47834326425623) (lf 1130537656016338952) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986913385) (lf 9530114062) (lf 7986913385) (lf 7986913385))) (node (node (lf 118207768879239) (lf 109964249694280) (lf 17181638736) (lf 118207768879239)) (node (lf 101717107875993) (lf 94563637657644) (lf 101717107875993) (lf 101717107875993)) (node (lf 6376054863) (lf 1130512369261789222) (lf 6376054863) (lf 6376054863)) (node (lf 3309861) (lf 108861718052886) (lf 3309861) (lf 3309861))) (node (node (lf 53330676293657) (lf 7895981166252251250712) (lf 53330676293657) (lf 53330676293657)) (node (lf 1614019) (lf 7527091336166825705524) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 1130533264412213352) (lf 7986864231) (lf 7986864231)) (node (lf 3440987) (lf 1062957271447273504) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208351879) (lf 774706001822973982) (lf 129754720993336) (lf 11208351879)) (node (lf 1417261) (lf 7895990176750040891422) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 7896125307828606435400) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662171728) (lf 8560181037701221892104) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 783713206178758790) (lf 819754099167117364) (lf 1071975470918910008) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 900812289283194920) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 1130534357884059662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640652350) (lf 7305586274501646270484) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 31337759301653) (lf 1080976071694614604) (lf 1153051262549065832) (lf 31337759301653)) (node (lf 352283) (lf 963864884029325356) (lf 352283) (lf 352283)) (node (lf 141302345474265) (lf 16846323828) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424565) (lf 8707745990788493377558) (lf 3424565) (lf 3424565))) (node (node (lf 99517413531813) (lf 810731501045317656) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 918833285667848244) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 7305577260705321746440) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309929) (lf 127557845188640) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 127554355527716) (lf 1204359)) (node (lf 127005875314855) (lf 7527172385566955733016) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259986953) (lf 7527172402059630149686) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 118756382867464) (lf 16040960235) (lf 16040960235))) (node (node (lf 92919001325701) (lf 774711505823563816) (lf 1769552) (lf 92919001325701)) (node (lf 11142328850567594852366) (lf 918821190502973470) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843434569) (lf 8855401037858544992332) (lf 62127843434569) (lf 62127843434569)) (node (lf 958549) (lf 9395503116) (lf 958549) (lf 958549))) (node (node (lf 46732801122309) (lf 918834384642531382) (lf 1098997069488488516) (lf 46732801122309)) (node (lf 7010591510958326464662) (lf 1008898681950863400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 1130538756467507222) (lf 680011) (lf 680011)) (node (lf 3383707) (lf 134150351650836) (lf 3383707) (lf 3383707))) (node (node (lf 119309428007049) (lf 6715326495137909162008) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058221) (lf 900815587818078254) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 1130534361507938372) (lf 1990851) (lf 1990851)) (node (lf 3293509) (lf 1107975676205760544) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 878296495538143256) (lf 9002902910864219226148) (lf 4630683653)) (node (lf 57727112224777) (lf 1008889885857841176) (lf 57727112224777) (lf 57727112224777)) (node (lf 972888033719779464) (lf 1008906378532257846) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057627309) (lf 107761266884616) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9887797121270128132100) (lf 1008898686447255592) (lf 130857722298476) (lf 9887797121270128132100)) (node (lf 12282405043) (lf 8855355976573503766558) (lf 12282405043) (lf 12282405043)) (node (lf 1089988771729391762) (lf 1130504670667014152) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986798679) (lf 1153051256375050252) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447049751) (lf 13086916672) (lf 1098997069622706246) (lf 47832447049751)) (node (lf 35737953542185) (lf 7896017206044386557996) (lf 35737953542185) (lf 35737953542185)) (node (lf 794717) (lf 138005084799008) (lf 794717) (lf 794717)) (node (lf 3408153) (lf 1062931982679539734) (lf 3408153) (lf 3408153))) (node (node (lf 86441664369572614550798358) (lf 756688305919426584) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819226783) (lf 8265060175009817395246) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 138004547862608) (lf 15638241445) (lf 15638241445)) (node (lf 3342673) (lf 891813885987192864) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4764803079) (lf 89620398899224) (lf 8707745999584586399782) (lf 4764803079)) (node (lf 8560118005452542083208) (lf 7379472335485979164702) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535388872717) (lf 5637783616) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058031) (lf 8781478916191355863048) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 25840603750411) (lf 1008900885470511148) (lf 8560181064089500958776) (lf 25840603750411)) (node (lf 99517816152213) (lf 7379481348182792060968) (lf 99517816152213) (lf 99517816152213)) (node (lf 12617996332616565440534) (lf 137998104789004) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 206716105818168) (lf 7305739393590442262542) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 118209782145171) (lf 1080973869248479299) (lf 1099008059235991632) (lf 118209782145171)) (node (lf 101717040857240) (lf 900814488709169196) (lf 101717040857240) (lf 101717040857240)) (node (lf 6375989279) (lf 1130534359494672422) (lf 6375989279) (lf 6375989279)) (node (lf 3260711) (lf 134150485868566) (lf 3260711) (lf 3260711))) (node (node (lf 319523) (lf 6715398552731947221016) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 900818886352961588) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 1130534364192292972) (lf 7986798631) (lf 7986798631)) (node (lf 3375457) (lf 140750642249760) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13356032135) (lf 878300893987373086) (lf 108864805060676) (lf 13356032135)) (node (lf 90673421238057828838834188) (lf 7379508364282998194206) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062970472097464460) (lf 963880277192065096) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303419363561) (lf 1153030365385375752) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9530605704) (lf 900818892459933748) (lf 1153049060304551992) (lf 9530605704)) (node (lf 31339772698647) (lf 963862685005905960) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509769) (lf 1130504671472320532) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248944352) (lf 9932374036) (lf 17248944352) (lf 17248944352))) (node (node (lf 18143619751945) (lf 117660831105102) (lf 1153052362329145452) (lf 18143619751945)) (node (lf 1548459) (lf 8855401020266358947884) (lf 1548459) (lf 1548459)) (node (lf 140752589668568) (lf 1130511270958104632) (lf 140752589668568) (lf 140752589668568)) (node (lf 3359035) (lf 1044917583902015510) (lf 3359035) (lf 3359035))) (node (node (lf 99517413499013) (lf 8855247886883911794712) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768226848834) (lf 98961684283444) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047028777) (lf 8781316786604770230280) (lf 7047028777) (lf 7047028777)) (node (lf 3375473) (lf 17181638688) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 135250937036836) (lf 1335435)) (node (lf 8486285992611741450374) (lf 8265042148516679974936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874249) (lf 8265042165009354391606) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 1098953083653980168) (lf 1941613) (lf 1941613))) (node (node (lf 13490266249) (lf 819747502097350696) (lf 16375513168) (lf 13490266249)) (node (lf 105015105872015) (lf 1008893184392560670) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192781) (lf 1008923970718318670) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443654372) (lf 9002749775282748817420) (lf 16443654372) (lf 16443654372))) (node (node (lf 12147925139) (lf 1008913531129298998) (lf 9003074065242245660740) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 6641611587432091074604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 2056224) (lf 1810635) (lf 1810635)) (node (lf 3260681) (lf 882786896194338836) (lf 3260681) (lf 3260681))) (node (node (lf 972878684850651272) (lf 711652309242986520) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592311) (lf 963865983540789294) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 140754334285892) (lf 7315726437) (lf 7315726437)) (node (lf 3227975) (lf 12348489760) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 819744752580083736) (lf 107763280150566) (lf 11074084997)) (node (lf 101716168335525) (lf 8855446045267516456984) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 8855446061760190873654) (lf 1663051) (lf 1663051)) (node (lf 1080994218401956012) (lf 127552476479496) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 11610988683) (lf 810742495423397932) (lf 135255903092846) (lf 11610988683)) (node (lf 16308953267) (lf 1080950779504345118) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262509879364) (lf 1130512367248523272) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 135805995245751) (lf 9529720846) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 84023517546408279848181766) (lf 123156241842240) (lf 9003074066341757288518) (lf 84023517546408279848181766)) (node (lf 3825639465) (lf 819749695416352812) (lf 3825639465) (lf 3825639465)) (node (lf 15101305037) (lf 1130504672546062372) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 90170020102166) (lf 3408159) (lf 3408159))) (node (node (lf 104464276177038) (lf 6420241640352802766872) (lf 104464276177038) (lf 104464276177038)) (node (lf 11806208975238779568160) (lf 1008901980485697582) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547845) (lf 138005219033168) (lf 16443547845) (lf 16443547845)) (node (lf 3473749) (lf 1062950674377408544) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2617434119) (lf 963877532842246168) (lf 1098969576328790054) (lf 2617434119)) (node (lf 3154485291) (lf 7895981169550786134046) (lf 3154485291) (lf 3154485291)) (node (lf 100344237589254090412032012) (lf 117653516222528) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131957436268718) (lf 972885280778911752) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 9961593105864873598982) (lf 1080971124496269356) (lf 118759604486200) (lf 9961593105864873598982)) (node (lf 134702591025317) (lf 7527082322370501181480) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 1130531059214909452) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056427) (lf 1153022669206519822) (lf 2056427) (lf 2056427))) (node (node (lf 118209782145159) (lf 112155823800387) (lf 140753863868496) (lf 118209782145159)) (node (lf 516157) (lf 918828887218683948) (lf 516157) (lf 516157)) (node (lf 14967038111) (lf 16845832248) (lf 14967038111) (lf 14967038111)) (node (lf 3457321) (lf 828744800177422358) (lf 3457321) (lf 3457321))) (node (node (lf 1466531) (lf 783709903281045528) (lf 1466531) (lf 1466531)) (node (lf 97926681115943860034904130) (lf 963869282075672628) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257863) (lf 1130538762775740532) (lf 15638257863) (lf 15638257863)) (node (lf 3514795) (lf 1062958370958917664) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143286557491204) (lf 107212987432990) (lf 129755526299716) (lf 9740205143286557491204)) (node (lf 130303739076749) (lf 7896017198347805163550) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806791) (lf 1008916274136907848) (lf 61028331806791) (lf 61028331806791)) (node (lf 140753663541480) (lf 1071931485487497224) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1204243) (lf 98966985883700) (lf 8560181070686570725444) (lf 1204243)) (node (lf 65424633258007) (lf 900812289685913640) (lf 65424633258007) (lf 65424633258007)) (node (lf 123159866687688) (lf 1130533258775068692) (lf 123159866687688) (lf 123159866687688)) (node (lf 17248944352) (lf 1062930883167911956) (lf 17248944352) (lf 17248944352))) (node (node (lf 10330428900450345598996) (lf 117658683621460) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2056383) (lf 7527082325669036064814) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 1130533261190987832) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 8781713111068560949270) (lf 3350935) (lf 3350935))) (node (node (lf 8412490009117514285188) (lf 819738700300075032) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118210990497927) (lf 1008905279020630068) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608430249) (lf 7231799291609604079624) (lf 128108608430249) (lf 128108608430249)) (node (lf 3252619) (lf 140753326932000) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 972868789983297572) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553314) (lf 900803493190172696) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1035945575395639430) (lf 900819985864589366) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461640) (lf 8781325793804024987656) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10268778631) (lf 89620801552414) (lf 13288210502) (lf 10268778631)) (node (lf 1062952877763625100) (lf 7527091324072197799966) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100949364644900102929465414) (lf 963882476215320652) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662515) (lf 1098997065461956616) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 963869282075697204) (lf 118760409792580) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 918826688598081576) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159866572952) (lf 1130494776001740822) (lf 123159866572952) (lf 123159866572952)) (node (lf 3293443) (lf 101165002326036) (lf 3293443) (lf 3293443))) (node (node (lf 119307280507029) (lf 1008923977362178134) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548349) (lf 7379517380278345973806) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 891820483057057819) (lf 1925351) (lf 1925351)) (node (lf 3506497) (lf 828752495148040224) (lf 3506497) (lf 3506497)))) (node (node (node (lf 872488965) (lf 734173610880778264) (lf 9002839860469435924516) (lf 872488965)) (node (lf 22542605918217) (lf 8265060162915189489688) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125705) (lf 8265060179407863906358) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584194605) (lf 8707601867903835865096) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624254603) (lf 918826693899681832) (lf 16376332404) (lf 13624254603)) (node (lf 1071952929991475342) (lf 7896107270340352737310) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396716473473078755400) (lf 8855446079352376918102) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16443539636) (lf 134149814779916) (lf 16443539636) (lf 16443539636))) (node (node (lf 810731505810817156) (lf 112155286831139) (lf 118760544010310) (lf 810731505810817156)) (node (lf 31339772813337) (lf 7895990184446622285868) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728715) (lf 138001997414432) (lf 1728715) (lf 1728715)) (node (lf 3244303) (lf 9003074038853966594068) (lf 3244303) (lf 3244303))) (node (node (lf 12617678988) (lf 6346436649659320827928) (lf 12617678988) (lf 12617678988)) (node (lf 4228309023) (lf 900815588623450158) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 1130533262130511942) (lf 7315693605) (lf 7315693605)) (node (lf 3457357) (lf 15570108448) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074183301) (lf 900803493190197272) (lf 129753513033766) (lf 11074183301)) (node (lf 101716168319113) (lf 756691604051656734) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772262603) (lf 1008916274136809536) (lf 15772262603) (lf 15772262603)) (node (lf 7584210991) (lf 17180983304) (lf 7584210991) (lf 7584210991))) (node (node (lf 1417357) (lf 918828892922937388) (lf 7305793459875714990136) (lf 1417357)) (node (lf 64325255864341) (lf 8855401012569777553438) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509764628) (lf 1130533257969762312) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1112522164304265398) (lf 7305649321597894688782) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985504407) (lf 109962102161480) (lf 129756868477008) (lf 100615985504407)) (node (lf 3825541145) (lf 900814488306450476) (lf 3825541145) (lf 3825541145)) (node (lf 6510338127) (lf 16845684774) (lf 6510338127) (lf 6510338127)) (node (lf 3178789) (lf 7305658333195195957270) (lf 3178789) (lf 3178789))) (node (node (lf 35736342749209) (lf 7527046284777389129752) (lf 35736342749209) (lf 35736342749209)) (node (lf 581699) (lf 8855446057362144362542) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 138005085618292) (lf 7986815079) (lf 7986815079)) (node (lf 3490135) (lf 107757508788256) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208302727) (lf 1080971123154092056) (lf 108863999754296) (lf 11208302727)) (node (lf 11745452171) (lf 7527055295275178770462) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871693) (lf 1080987063388209216) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946257) (lf 1153029265873731592) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745353871) (lf 963865983540813870) (lf 1107986671322398776) (lf 11745353871)) (node (lf 9002857885867424759972) (lf 7527091329569755938856) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 16845488142) (lf 135804116066455) (lf 135804116066455)) (node (lf 208914457788476) (lf 9003074035555431710734) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 1253401) (lf 1008918477656555596) (lf 1108019663248212084) (lf 1253401)) (node (lf 516139) (lf 94563637772332) (lf 516139) (lf 516139)) (node (lf 1585320401457250336) (lf 16846225512) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457327) (lf 7305793441184017317910) (lf 3457327) (lf 3457327))) (node (node (lf 88255274414894044227608610) (lf 810731500105793560) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1026932878649893058) (lf 7896107282434980642868) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781959) (lf 81372987424776) (lf 16577781959) (lf 16577781959)) (node (lf 3342691) (lf 130849266335776) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 108862657576996) (lf 1335429)) (node (lf 100617059377319) (lf 963853888912883736) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 963870381587300406) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992018976014504) (lf 828737101985218568) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10268778629) (lf 963877533244899358) (lf 130855172161606) (lf 10268778629)) (node (lf 61026049777679) (lf 8264961087021922041886) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412365) (lf 1008918473160163404) (lf 53331750412365) (lf 53331750412365)) (node (lf 958579) (lf 9003074032256896827400) (lf 958579) (lf 958579))) (node (node (lf 1220629) (lf 1008913530995081268) (lf 140750642348100) (lf 1220629)) (node (lf 135802102669479) (lf 963862685006020648) (lf 135802102669479) (lf 135802102669479)) (node (lf 778323) (lf 1130531059885998102) (lf 778323) (lf 778323)) (node (lf 3449251) (lf 127553281785876) (lf 3449251) (lf 3449251))) (node (node (lf 101715094446217) (lf 6346391613663047041048) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 7896026214343152943150) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 138003206406212) (lf 1990891) (lf 1990891)) (node (lf 3195205) (lf 1044925280483049504) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 878294296514854936) (lf 8707745998485074772004) (lf 2483134469)) (node (lf 57727112241161) (lf 1008889885857792024) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 1008906378532208694) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873069) (lf 972868788104249352) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1155085) (lf 92369916166184) (lf 130857453863016) (lf 1155085)) (node (lf 1466419) (lf 918821191039942686) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 1130494775062216712) (lf 5704933395) (lf 5704933395)) (node (lf 974951) (lf 1153029266142167052) (lf 974951) (lf 974951))) (node (node (lf 47830836387863) (lf 13086867520) (lf 1107994367903793222) (lf 47830836387863)) (node (lf 4362543159) (lf 7527082324569524437036) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 138004547862560) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 828744798566613014) (lf 3211543) (lf 3211543))) (node (node (lf 120958896734348) (lf 7379454317788934766616) (lf 120958896734348) (lf 120958896734348)) (node (lf 516127) (lf 918829986730311726) (lf 516127) (lf 516127)) (node (lf 15906709733) (lf 140754334302278) (lf 15906709733) (lf 15906709733)) (node (lf 3178833) (lf 16509747232) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1006706695) (lf 918841536568459288) (lf 17181229094) (lf 1006706695)) (node (lf 828755251310133384) (lf 8855193846986918133790) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535388921925) (lf 963882476215304256) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927727) (lf 972878683709046792) (lf 7449927727) (lf 7449927727))) (node (node (lf 13758472325) (lf 94563637682220) (lf 1153029269094957112) (lf 13758472325)) (node (lf 93091568025196665124454420) (lf 7527046293573482151976) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426781003799) (lf 1130538755527983112) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986913337) (lf 129751902421006) (lf 7986913337) (lf 7986913337))) (node (node (lf 118209782161559) (lf 963880284506996808) (lf 1062977062656868432) (lf 118209782161559)) (node (lf 101716973658265) (lf 963864884029161516) (lf 101716973658265) (lf 101716973658265)) (node (lf 778327) (lf 138003206160422) (lf 778327) (lf 778327)) (node (lf 3326245) (lf 10066984982) (lf 3326245) (lf 3326245))) (node (node (lf 1297071879269629976) (lf 8264916047727113371672) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1630403) (lf 7896026217641687826484) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 1130534363923857512) (lf 7449927751) (lf 7449927751)) (node (lf 3490139) (lf 1071964470836232224) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355835527) (lf 878296495940796446) (lf 130854232637496) (lf 13355835527)) (node (lf 59926403915789) (lf 8264925058224903012382) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464516) (lf 8265060189303468556360) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792662138960) (lf 8707754990291166740488) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9597722761) (lf 98966985769012) (lf 1098997068683182136) (lf 9597722761)) (node (lf 9002857885867424645268) (lf 918826688061112360) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 1130493676355878932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014640521278) (lf 8707538824106122330132) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 18143619768329) (lf 1080976073842098252) (lf 9076870068527682142312) (lf 18143619768329)) (node (lf 11584834534455200006170) (lf 1008900880974118956) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123709958095064) (lf 16509747227) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506485) (lf 972886381230080022) (lf 3506485) (lf 3506485))) (node (node (lf 95119098552453) (lf 810731501447970840) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026932878448541828) (lf 7896125296833490157620) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 666607517010395144) (lf 1908841) (lf 1908841)) (node (lf 3342697) (lf 130856380121120) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 129753378816036) (lf 1335431)) (node (lf 100617059360903) (lf 900803493592891416) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 900819986267308086) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 1044909887320227848) (lf 15906726091) (lf 15906726091))) (node (node (lf 110512261111941) (lf 878296496611885096) (lf 15570108496) (lf 110512261111941)) (node (lf 91277957943849737030778894) (lf 86866653610014) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192783) (lf 8855446073854818779212) (lf 62128917192783) (lf 62128917192783)) (node (lf 958517) (lf 828739301008474124) (lf 958517) (lf 958517))) (node (node (lf 83418980840614172431630340) (lf 100066497560630) (lf 8707908145663846449220) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 1080956277062533160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955020955674) (lf 137999715434528) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3178761) (lf 972878684514353172) (lf 3178761) (lf 3178761))) (node (node (lf 828746454143238280) (lf 711652308303462424) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548469) (lf 918829986595995694) (lf 1548469) (lf 1548469)) (node (lf 1990819) (lf 1130537660042870852) (lf 1990819) (lf 1990819)) (node (lf 3342661) (lf 140748494503968) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 783709902542848024) (lf 1044953871812460580) (lf 4630814725)) (node (lf 57728185999369) (lf 1080947480969510936) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044945627757707400) (lf 1080963973643927606) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080994218402152652) (lf 108860778528776) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1155211) (lf 1008913530189774888) (lf 134156257230956) (lf 1155211)) (node (lf 12148170899) (lf 86867056377886) (lf 12148170899) (lf 12148170899)) (node (lf 64327135158341) (lf 882780298318929928) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 1153055654421626892) (lf 7986667575) (lf 7986667575))) (node (node (lf 84022336846697872777953286) (lf 117658683621440) (lf 8707908146763358076998) (lf 84022336846697872777953286)) (node (lf 35737953542169) (lf 8264952087519248678956) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241820749) (lf 138005219033120) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 1071939182068498454) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572614550798350) (lf 7895963151853741735960) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 105015575691422) (lf 8855355985369596788782) (lf 105015575691422) (lf 105015575691422)) (node (lf 16443613413) (lf 130849266335771) (lf 16443613413) (lf 16443613413)) (node (lf 3375445) (lf 101160438923296) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1543626759) (lf 83568521404440) (lf 9076689888258703278118) (lf 1543626759)) (node (lf 1044936279962468488) (lf 7527046288075924013086) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928820162573) (lf 117653516173376) (lf 59928820162573) (lf 59928820162573)) (node (lf 131957436268774) (lf 9002839845076273135624) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 25840603750407) (lf 1008900880973979692) (lf 8781541992974418231352) (lf 25840603750407)) (node (lf 134702322573477) (lf 8264925063722461151272) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104422856248672278) (lf 1130494775330652172) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 206716105719864) (lf 828740402130911246) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 100615985488007) (lf 112161125417036) (lf 140753326932048) (lf 100615985488007)) (node (lf 833265998702641304) (lf 900814489111822380) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 778271) (lf 1130537658029604902) (lf 778271) (lf 778271)) (node (lf 3309863) (lf 135249997512726) (lf 3309863) (lf 3309863))) (node (node (lf 1351843) (lf 783709902341521432) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 918833285130879028) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 1130537662727225452) (lf 6912794663) (lf 6912794663)) (node (lf 3408225) (lf 108857020432416) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 819744752982736926) (lf 13153992772) (lf 1122313)) (node (lf 11068532865973856010252) (lf 7527082316872943042590) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1062970472097415308) (lf 1008916274136858696) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 141303419347177) (lf 118756383260680) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1163404) (lf 900827139937992756) (lf 1153055657374416952) (lf 1163404)) (node (lf 65424767508519) (lf 1008898681950699560) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509721) (lf 1130511268542185492) (lf 123709622509721) (lf 123709622509721)) (node (lf 2105584) (lf 828743699054985236) (lf 2105584) (lf 2105584))) (node (node (lf 31338296188949) (lf 123151745400899) (lf 1153055660864077932) (lf 31338296188949)) (node (lf 2056381) (lf 8855446056262632734764) (lf 2056381) (lf 2056381)) (node (lf 140752589652184) (lf 1130512370469748792) (lf 140752589652184) (lf 140752589652184)) (node (lf 3391803) (lf 1062931982679932950) (lf 3391803) (lf 3391803))) (node (node (lf 125906229502117) (lf 819738699360550936) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 963869282075787316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 6124994647185017716744) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408241) (lf 1099005860212703264) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597579) (lf 3441023) (lf 17181212708) (lf 1597579)) (node (lf 8486322021408760414342) (lf 8855337958876459368472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119310502125765) (lf 8855337975369133785142) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584194667) (lf 140746615422984) (lf 7584194667) (lf 7584194667))) (node (node (lf 110512261243017) (lf 92369916002344) (lf 16509747280) (lf 110512261243017)) (node (lf 131403384938639) (lf 1080950779504230430) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901350691461298487368) (lf 1080981565829988430) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 134706416615604) (lf 107761535320076) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10268876933) (lf 1080963977066709046) (lf 1153051260133146692) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 6715398563727063498796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 138001057775648) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 8707745989688981749780) (lf 3293449) (lf 3293449))) (node (node (lf 253979) (lf 711652309645639704) (lf 253979) (lf 253979)) (node (lf 4362592303) (lf 1008901980485582894) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 138001997496390) (lf 7852597349) (lf 7852597349)) (node (lf 3293511) (lf 13153894432) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 83567178965016) (lf 108862791794726) (lf 13221568645)) (node (lf 128104447402149) (lf 6715371534432717832222) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302231115) (lf 918844280247222336) (lf 5302231115) (lf 5302231115)) (node (lf 1067481769849749676) (lf 129751499767816) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13758472331) (lf 94568939257900) (lf 17181818990) (lf 13758472331)) (node (lf 1482805) (lf 963857187447930910) (lf 1482805) (lf 1482805)) (node (lf 12544200348022960848916) (lf 137997836746760) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 135805189939383) (lf 891790796242812942) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 87421443301523) (lf 123151745310784) (lf 9076870049835984470086) (lf 87421443301523)) (node (lf 3825639449) (lf 819749695819005996) (lf 3825639449) (lf 3825639449)) (node (lf 1843421) (lf 1130533259848810532) (lf 1843421) (lf 1843421)) (node (lf 3440927) (lf 7231862349700968775702) (lf 3440927) (lf 3440927))) (node (node (lf 122056462221454) (lf 6641602569237720039448) (lf 122056462221454) (lf 122056462221454)) (node (lf 1441187619047702560) (lf 963865983540953134) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16443547813) (lf 17181925456) (lf 16443547813) (lf 16443547813)) (node (lf 3490133) (lf 1071957873766367264) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4764917767) (lf 1008889885857439768) (lf 1107976775717748774) (lf 4764917767)) (node (lf 3020251147) (lf 8264916051025648255006) (lf 3020251147) (lf 3020251147)) (node (lf 100344827939109294114947084) (lf 123151745450048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957436235950) (lf 8560172030501967134728) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10671480971) (lf 95668450885678) (lf 1044936275599687736) (lf 10671480971)) (node (lf 134702591025301) (lf 810740297540993064) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 1130533258238197772) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852630077) (lf 8707754993589701623822) (lf 7852630077) (lf 7852630077))) (node (node (lf 7895918115861830975622) (lf 112163272949836) (lf 140753998102608) (lf 7895918115861830975622)) (node (lf 499763) (lf 918828887621337132) (lf 499763) (lf 499763)) (node (lf 1843297) (lf 16845930564) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 972878684648570902) (lf 3391789) (lf 3391789))) (node (node (lf 1351717) (lf 783709903683698712) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 1008905279020466228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 140753863868443) (lf 15638257831) (lf 15638257831)) (node (lf 3539297) (lf 140750776483872) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9740205152082650513412) (lf 900827138461597726) (lf 130855037943876) (lf 9740205152082650513412)) (node (lf 846771849111306380) (lf 8264952079822667284510) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523106831) (lf 1080973869248577608) (lf 44535523106831) (lf 44535523106831)) (node (lf 140753663525096) (lf 1098953083654373384) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1543675923) (lf 107214463942708) (lf 8707755023276515573828) (lf 1543675923)) (node (lf 65424633159703) (lf 900812290088566824) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008925627905540248) (lf 1130534358286712852) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248944352) (lf 1071938082556870676) (lf 17248944352) (lf 17248944352))) (node (node (lf 10330428896601853558792) (lf 117653516222531) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466539) (lf 810743595673223214) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 1130534360702631992) (lf 1925349) (lf 1925349)) (node (lf 3375425) (lf 1153051257046138902) (lf 3375425) (lf 3375425))) (node (node (lf 8412526037914533249156) (lf 819738700702728216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575462789314) (lf 1080962874132299828) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132506789388489) (lf 7305586267904576503816) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375481) (lf 140753461166112) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p32113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7542eb820b07f20bc426486c6a5ff132436251a7801200648d347998f3205cc403871701014bf68fe879aa5f71df43d052f98fa61d5a97bc52308dd4bd62c7866089bf137c26d852ca5e7498c3f452f18c7249c62c7869c89e30f3c211927089df13bc29084f0a41f01d490752ef8d0616f42cc52ed8b7a49ca975c5d309a20fe2974c7ed01024b9e3e9871ea5cb062c971c06501410c762f3806908090c6e18d837906394b862d8860aa5bf1a7415c86a08e4f1ff439352dd89c6101296dc00902bd0ffe1e783fe82db075407f816d05ea082c09d875525b31fcc39842ef80de100a175c2ef06e60baa96bc5590add47ee03a91faa5ab05242ae84eca5a713841ff52d1871a0e4c5954efb9f7205960bc8efa82c3059400a8160a59f0cd435352cd83ae010c0fc52458742152c92246a7868e0d0c4f346a18d4e16043504641803602fc8d7463d8c8215fc31e52cb84e64b2640987618ff61d82963c1a9020a46ba962c6f70ae94b0e2e082008cb3185432c52c186e24afe2ad81c2a57b14fc952422187660ed411052bb87620c5295cc10502bd1fbe3be87ee8d93041409346c58d8a162436452b7a132426c3329096a393472429652b583b217a411047f78c921fda959c53f0add15de1e6853d07dd15d62bb85190ae91dee412836f0f161dea958c305103e1dce4028772a55f0f342de83eea55b15f432c52ab879a17041f752a98d861b0418984eaa54f0c4427552a58ab615ba951c1db04c60092943c055250d4a862ec8656a53f0bdc105465b8512196a94ec5d707ef0f1c1fb529b804e00bc7145167a2ce1b4c8785299878e01841fc52978d9e43aa94ac1d90bca1662949c1d502de0bfc03d820b2523197c38b528f8216136c25a475188261d42946c0a100c603da945c8090e314a0e32f87e88ea31d44941807ea513498c3d75287878e0fdc03f92858f324a0e40387169033206440d87b6a50335b493fc6cd1ae149f63668dbca4f710742088cbc858736041618d00a4f31a546805277897a49d640887bb900a1eea939c3cd085a49c601f83eca4df3ebc3668faca4db166436d86890a591d461e381d50ea21e6410586b707f149ae2ec8608a4d30ccc1a28c06901b0e7c1dd470d901a1c343eb85629007204436a870f8e1e200a933c38d0dc5499629a86e087bf0f141ef43f5878e0fd2931c8070f3149867c28fa704523e6292fc2f715c92aae6248aab038e287a0f4c1d303d13bae0ba816f02f63baa92ec2a30cb5496e2798502a4b30e4437152578bb2181a92ac6730ded494e1e285a1082e0f7a928c43f0a6611720e2c1490aba07128d4c3b3235149169228562a49f067c1d3812d036949360cf83ab01b206da915c39f2455492e35886eaa4930e4c31586e6a48f1594922c3bf24871f6c3ee8786a48314c42b047f78a7618943fb523f89ae1f1439f523d83ae00f42df82dd048e07fa91dc04907d148e630c844a880f01cc20352378aca48d63788737a3161f52273c8050e6d101e1e784e70bce101a919c5b307cd48c60ec830d0486087a917c2bd070948b615a8316a4570e341df52298092049a913c01b02bd489608281628e57202439552238b82012c1f547958fa61e523a4c8090e9148862ee921a820f041c1c2521f820a011c17181268e9f1384363470b8e161d3a90ec5c50b8e42f2200c3cf0801486e1e78402a42f178c2f582a4a41f0f3c90b473ba41e1cea8cfc64305511eb68cf87aca433185432b52178bd6100a90ac5e9043d484e0ec8220a42314fc8bf520f90361f52906c2610551482e2f39209879e101a903d1f90ac948161e785eb080d1eae40d87aaa4071e4c396c7f30e594806341869ca3ff14f423851fd90121e3a8fdc5eb043d1f0640d87c08e231c443d6475f901e1d7a8fcd1930fad47de3e0881b101547d6302843a8f8f1f743e347c58e1e1f128c0c541230147ce3c788090fd547c634b83910dc947be30a8638a3db1fd433651eb8eda201440846858db61a1429651e984c20a92307c5db0c0d1836306857d0c1d479e2c4858f0cad47962be857f0cad478e2a99196a3c3178436147f59032206c3fa47158e2a206437847f98e221fe28efd18b101547762a986450dd50ab618f837f0559476e0ed81dd0709476619c8553074619148ead1d50779475e1308284a3ab460c37851878c8a461a8e9c4490a59474638a87710609473e8db83bca39b46dc1dd51cb83da0e5413f51c9821607023b5c80f0ed5471e1e883d30a59471615882cca38712ac26051c18956135a8dfc38d0742189c8dc51bd856a46ee1308395070946e619c869707761b8c8dbd1930f0146d61a2833913d146ce4cc8a7523630e5c09081aaa35f06b40d48397024d46b61588304a3570d340cd51a9828e07028d3c5bd07d946963a3865f900e1d4232ec65d0b0e197a8d1c8250f130eec389c7130f11468632386b30dd91f8632285530d661baa381c7030fc215ea8cfc7fb10414676378919b852a20843b3c7fb0ecd46662ab86f0a32f1914378476590361d928cac10500491fde33686e70fee464e407880ca3231dfc8c7c81b0e75463641187418fba1d028c5c81b103146261ca8280a30f0e8c2a986f1230b0efc8c1c81910361dfa8c0c0d122ff0e640d643c3892e151c2b243c187860d741e0517d8c9219ba2b4c44708dd159e2b485090acd) (ReplayFast.packedGroup 6 0x1a249a950298812403c23f87db26024cf480e5023a03e495480b5021a512128a7c4c03125553cfe34193529e0b16a41f04ec5839a2aa2551c371063d203e2d983ea9013148c2b94137826e2022282c5db0c1504de7619013032a4ddc09b85050132403c808847f1e7a402c4078afd154606f41d98c1706563102407c1b31f091cbe0de83b3076a086a395c2b7021904de0b3850520224c8c4078191032a4ddc8168ec51e7e015c7c481b32042408c12280670bbe4d3c10f92e105e20bac9bf847f20523c1481a80ff006a0b1c25d8137022e1cac397537f948e0cf453c5023901e06549bb8ec50132408c23f900ea04740b4811931b8bb64c6a811d0211e7e3b147c481b306364dfc9bc84fca043408c2059020a6ff2a241988a469f1719d43034f899f12102c7c5537d8bb64c1a9a7c0670bbe4d3a991c0f700724dd49bb9323202140c6818900a9e8312ec6354f3f9e82102c79f537b8062172495592fd07f140ae291856e8f231ecc3c8480f901e01a43fe902b082e40da9bcc55b037d4dde0348400a6eb16cc9925373889202b2156c3b105594db61bf831e9d8f0f7c2bc83f69d8b3b1c2058ec48a0b4db40328505001a058c0af83b3007200ec0e1851903514db60478504a06747cc994502da05a40cc20b90288a0b0194282936d01424b940c49024a6e3029c2329238a6df4ca42d080350fd647f41f0536d813220229b5c37503554da62e483f6a65316842fb5323a01e104480a5313a5121292282c5051f094c0694e92efa5f24c12955c45524a540b6208840b2059141628292e520254a5e33a860ca52702dc012450580ca40449558099252e404c28292931e0605dc50b847f1d85495e8f29256a5d7479c9a952aba022019404c9297202614149498ec3081611fc1908f03201a05dc97682eb20360b1c4f652a98afa49ca94bc401201d4a4e0829322a4a3285c62081cd066e31dc5f1924b8a7e0e5c0d652458a7e06a2818d015045a401240dc5e50439203e818840b205520262819012900f0bc40b048058bd610123fec5dd08091fee03093008ea317543a847f38bd24aa23f8c05125251f9e0e592448fcb012c95547dd879a4bba3edc06126251f4e1e392ea8fa3018499447cf8d9a4a5a0b2c17b02c91f362a7924a8f17123c92841b7833e06da0f3c1d303cd07ae0e981ea87bb0f141ee43e3878a0f8a0dcc19f037106d60cf81b4841b075410643f9878e0fe2104c1d50411081e0ea820687f70f1c1fd40a38f16028a3bbc7dd0eed1efe3ee87da8f531f743df477d8fba1ea239cc7dd0e711c863be87208e0f1f4c383479f8fa61e7a399c7d30e65184e3fd86128f4f1fec3d3475d8ff61d723b6c8050ed91d6e402875a8e47203c3914705901e1c123d1c80f0f451de640d87788ee3206c3b847458fe61d123d9c7fd0f651d0e3fe87428e4b20243924701900e1c02309c7f10c2515ee3f3857a8f971f942bd45178fa2145a3e4c7cd0a2d1de63e485168eef1f3c28b47238f96145a1b7c77906dd1c163bb836e81471c8c05140078e0a001a380c701000d1c1e3838006a5e316dc97853678b1e18e29b2c5d700c211fc1fb530580c24c12177c3cf05dd08860ec8220a587075c961528f87a64a3a94ec061253948e61e89238a49b1554926523b879a48ea919c3cd246509ae0ed826a843b076410e444b87a2112a100c1d7040107fe0eb81fe83f7075c0fd41fd83ae07f210dc1d904350fa61e683e887df0f341f74405879e101225ac3d3096907e60eb81f887d70f341f543e7879a0f9a90ac071242948c60389230a4470f34911536386fe0dec18b5361827e00929afc0df00490a1e0d880dc85070a0c1ba8286a6bb01a49adc5e324350c7621383cf09c20c729acc5890afa1a72988c5b9262146f61d891bca6af019c120930a8eb31df43ac5355820a00940648541089211d29a9c5e10d814a0e94185f6a6a300fc21692e4a46f152491b521583b20c4c90a534f83b208840de52f3a5e617da9a6c2f909a2306a9a5c30f06b119062a08640a617076498552d38bce4b4a3dcc80f0f7148160399204a69301d4902534783aa0a3c10453458b6e18da1f0c3c507c1082e0ea820aa68716dc90051fb83b20c348fd534180de482299fc02d00fd4cf617886c4a67716f434e530b8bd24c2a99cc683266f17a436053358fda1c7e3e9871f00fd4cce30a86368fdf1c843f785f6a65b063c99652dd80e64b720b6c05d02d94cc62ee8403879e01a420143ed803200241f65319831a4c62997c191265b00ec05053038b664c0a3bac4e50a051cc640d877506dd1c7639887f30e394cae16384bb022d4ca617a9304a64f0f3c2ee842908054bee0ec91fa8e13001c1fc92fb0e114c961e683eca6474ae40b1932187664afa98fc5db0c114c761bf82a2a637182c2c086c0a61b10bc9865311879a0114988531989ca0c440b0408583aa021298bc0ff02754b762ee83cf084a4b7298ac58d00494c4e1e382ff25d64c1497cd2f90f3d4c4623683ea88d711ac232852ca61f4a1404147e390121f8c2bd421f83b2087a210c5dd08424c362d9860aa53f075402980858baa4a7a041c08300020212985c30f043d4c0e1e69302a51749c431b478fa5161e3a984c1d50baa0bfc10553078d061b02981c04926054c160ea85d7041548c62ef9230a60710ac1f65301878e)) (q (ReplayFast.packedGroup 6 0x2e4012546983da093aa33c2b505d151962918474889f113c25e54058892420623a876588e20abe2dc932485231ddc40a425ba102504c9e8839903960e840cf9445018e28740d681a70a3e14bc0878121023e046463e838d17d21a6c372880b1022463c8c587650eda514419a83231606307404c80f101a60a4439882cf04b65012148c39906d60abca32838507622eac14885570dde080c0dc86a902520c6aa32c37b2546052ca31c213062951461c691cd0dc94206a098321210251440e593d1018e28741cc81ad034e31f4297810f02422fa4a30c2b10d3650faa2fc80b231651762ab93e6a7c314e436a93e10dc94f961dd877f23164f92a2dc3bb28b346dc37345278a4e11d2a2bc0cb01f5515621f845aa8a3504c5039451284650be1ca942e817b14fc05e52118d6e470205ed2110356010405e81190049514e087942d873250b2a28d413140e42041908399230230fc6218537018e069c087812117aa513e158943f872250faa26c3a70aa204d435b81b9060a1dcc39f544b89ee15d2a24c53f03554f461cc93d0a1030e64a0993d12101511e1139044a14f1ac437750818732420450381cb143942068538c1d188e031c1a583a12302069c5f48c7d18de1a8491d83890d2a3a9c84084592371429e0e58c070696031c5ea81a70d2e1a840c990a6a88b24940e58952a887031c0d3828504fe047ca20c5bb03fd50fe166876d287b2044372543b82420ba2a1cc1ed05cd50de40f94358e1e1b5aa19c6990da950c61028302a85f0484a16c0c7034d50ae35886b3183550a621f848aa84f40ac23a54258c8e47b2a11c6950d2e2f92a10c06301d9507e40a87bf0ac150769f38695103a464c9325413838e0724a09541b8666506635993e70d2a4fdaa0bc63501960a12a0ac53923e14f4629f93d0a827503c29f8c46a3db47b43785411999a05bc68951e78bc2479aa07c39927a150362ad91a8a7c70ed49f1540b875e1bbca04d18d036d501e2a9843f0f5950160ef827ea807187414254018ca21bc29ffc81d27fb464c8f847ad8de21eb424553fb8a721a5437253f9a3be1b929fbc6d527eb1c3c40f53f38efa208a9f8c77710454fbe3dd84bca7db154c1f986bb0956134a9f5c6bb0ddd4fa62a993e787524f9635986eea7c7039c95f53e18e1e20429efc09901e11f1e3e38822a7bb179c20153db8b7e07ea9ecc81127af1c3c36c53d5889614b29e9c8130f4e117a9e8c0c703594f3e1328636a79b011c0fc53cb875e06e437793c982521aa418c53c7841e0a8a9e2c5b503f54f0e0fd81f90afa002410e4f478a7e06b2716c073080137de7a38e2d00c2017c6fb4e2d9e8e38b402e8dfe9e8f014402980551e8d4f060c192b8a77f16d49dec03d03f944762d885b3223946560359194a777175c10444c58ef21edc2624f9580da3e529dcc4ab09794ede7ca829f02b603b21b7c3a5052a1d9c1b7535b80de4d6a9dac04301f53c1625d8f04903701b440d53b3808607f297ed2fd25394ec627192088e3f102438f53a3808e4e8a9d7c55d03854eb6038830d043d0b8e02385bf05c607fa518ca31091e28f29d5c7c309a54ea602283e8a473029c91c53a78b92105401585a30fdd186e30d826a8fdf1fbc03f53a58b82012c99244dd89ba1364296474b8e9607aa979c5c50cd211f497953a3849216d49d0c2db03fd4e6e162939aa73f01cc910539d8b5a0f7a9cdc5ab03d54e662e7802708fa4a1a9cbc5dd05dd1d2e3a58116a72b16cc215860aa7270bd457252858b9e0154013847d07ee4a1403e52f3a5e60fda9c8c3df23e617da9c7c05d05ea082a9c6c7bb0f914e2615a83b106314e1e28c84eca6cb15f490d535f828604329a2c5b503f91486290856e9f1717647c553398b8207fa3bdc77b0dd94c9e2e081fca60300f40fc522580d24c9a3a5c72d0e9548560909033872e11de2a081aa88e711cc28e84769f2b0a7c2f292129f2704149af92b890370a7c40d4f8fa0663e227c6c3b306311a2e259868b0219037606e8ec29f0f00c422a87ae9d8f158c39187d68f5f128c3d887af23fa498c763479b820a48a2397c66920311c9e15a82e4850f17a410e413784d2166206ecf8501ba1e6c9ab8241271a019c09b840920260654808901d00b611fc2e983f70f3a1c9c143872f100e3cf255cc6b114590a1e186821b02c20a2414348078366134455c479b81ba04dc3cd880708623e32403cf871f1e1b443698f9526723e4a3cdc1370f36405409b80dd00ce4e34912901108124c0423f805b0b920fdc3ce87270bd2485410e8289100e3cf2980d00b0da24072912c09d026d1d1694483f68e531d1439450298b0e18da403c057270d03767619005026e03743cdc4312025037609b8409271a40449b2879d0f6611fc1f89389202a404c216900d0f363cf403280dc8f37404c20490290be6489206ed3650f421d643ce87b30e4e1e6c8fe85d700b611fc06e828f2032201c912d3850949201e2d086630cd617cc80b93010c2a4d1417892251e05037640380dca68b00d41ef83e1089a12ec9a2901aa71b04dc80784272025201e0d8880704194e2e2ec85af0ce218229c4c09b026d4e1e0d980dca70b157c280538388a6494a9c0c79109454dfe94e928909414d3e2d78608a67b166c9355323957204b461651e7a3ce1b2a955c375035940d62f19208a05b) (ReplayFast.packedGroup 6 0x3da051c1031d8a07e40c2825b168e028c0f141e58a721a6c37492752385078e61f80c91e8e0e5c5ea9245021e0e1c503892112461a5c19f8c430a724feca1f881110260dac159876d0f761c3c16884c709821b5436c81e303ca0f541ef85150b8e1c243c68c410e06192c30940a39d8a155c1d78103140e096c5a381f9030a14fc29d92491016204c40b918b0f4e4f9c3779199180e1ac435586af188a15642b78c430d2a3104321918f0a76155c1d789211246067c21f86510c961de45ca84af0762028c0578f47248a03ec07b837501ca0a94107932e814710fc315853b0726067c13b846109020f6c1ec81b90f9604ac383825f0145254630b844a8973083c1ad4489811203e213bc53b27a652820fcc1c90396281a0c2cc47038e2872081cec504b62f9c24481cb02062d6c0c286a0834b1e041dd41858d1a0e2c1d08397024251e40d580af019231f42978c6f0c5652844058813102e1d843d3871318ee12e41c582771e220eec0ef85b706424b7c17241038912072c5ad83a1288a06140d28103237e32120d2cb5b190a03246378629015e0e2c29d863d0dce204c40b87610e2609dc1dd81df064206945f482c5216d069609082ea830b072c5ad838b030a02bc0648c6f1c5214ec31594a11016204c3d381f9034a25420fcc1cb015e02dc0608e29019231bc74e81ab03f204845f44e9d839602bc0648c6f1c5218ac1c594a110261e9c405853b0346254663b8c7d09723c52167c38b294507e61c594a110261d84408876d0c5625440d58c7d021e04640fc82cf004a2c0c0ef80870916307419191c49c53072c34a8c7c8f6b389c81c822f201106165ad818518de1ed4a6c8b02820751e45f440b1887e15540cf880b1026463c3d587790f4e116c22f83db0162040a3dac62b18fa0e2c0fc81a7072e2fa434d833503c2528440888130eda1d84a5541f98716043c0908be90d360cd40f094a123d60b420c2cc7d0cc62d6c0b3844d0a8206a4a6c811f024207e45818be9066a078434d90271d3a40440c2818f094e3d0c714929b0f6a0144390807c89132d1c6238393091230fc2a080c90352043c0908c4317aa14d4a5b94d915da536ca41870910220f543dd84c6a9b714d437488110eda52e2a6cc09901f51c2630e8472899b16fc100448b869a084c12742cf84ea0dac1674489988e2d1c24482ab891e3102153c2ab06f60a9a244c54b28ed040e0dc84890916040c266805f0b9e1c22a5bc12118861a6c5ea5479872e52daa3bc533283e492225cc19f0aaa10fc3bc84b908c142062a8947897cf3b140cf825b0a7e53345f38b4717aa536462194c3188a15442559477187e420421e8777102a520aa3bcbd518861a6c1c794a1102a310c0cf8551095651dc3bb54d98a72310a5e5c339065e2f2aa6bc3b1041e429e9b182a4a10314fc064908124892f9e12d8ec50742155c5f390a729ab0e2419c94c1a9820eeaa68c5b504015306a688780a86714fca6153f58dde4fd4a1950a784b63b141d0855717ce0ce4a6084f7214e31ec40f86b10e1e1a5c36a54c18a7e5304064856f248a148c840c11f2101534e314948589225212a60c25b1d8a0e842ab8be7071214fc2b7855918d62d5c853869729812f9ea668be5299a2cb41c5853f29a6530c5f354d38d6252bc37754d1a3264feaa19c3392865533e35891c0a99b14fc8d854cb903e1bbaa56c6970726189c371881110261db43b094aca993460c37750a7a14e31eaa63c0af021e4912a62c0c90351530e2ac84f70add53068ef94a08ed31dc43b4543b824250ec0d382e5018216fc0fe54bf8a6a47c2a5ec4b1021952ee31e9176a2e317cc8b85497a92e20428ccc3af233152e61c781e1067a0b42a5bc121034d52d629d86e6a9671ac4a58c6d527ea1bba8cfc0d3233d07ee2dd81fa9d8b3b1454954afa3be4feaa56c1e1295709c4a54c36b0595529e08781a6a94b083c15254a384ba09caa50c62b0a761ba28d9c53b24913b165528ec502ce096c52a838b27f6204c40b87610e26528453a91b302420e5c2a081a7154202bc315838b04ee09cc0ef836707760c8419782e5056a2a12a50c25b14aa0e2c55293fb102e1c4c408876d0d2a3b1415f83390d420eeca50839d14862a141a69070a9430e2c19a81e10d360eec1b282caa93f0d94166549d887e117aa4dc6a121ed526628194878ab215caa42c3a30c8a154c8f653fd8ae615d42ac85029d8b26640e68aa904b62954762853915493b161d1838b1d8a0e5c53a833707764ff43c04ec587460e2c7a380c91542492440b8713068a0eea12dc25b290a521c4cc93d11d89525e3dd84c0a92b085c95d54938d4245a2a43c25b290d18be319862f0b31524604780faa91f0e8ca46c54f214d522e358948987461bbaa43c87f0732031c0d3812128fe03eaa42c25b1525520e1c8869b0dc952063e384d6a8a71f548c594138a924f9a759c6b30da9096ea09825b140e0e648c08c3f27a2311ca17854b28a6031c75981a6a8ff0e6406381a70232047c04380992546510a759cbd518861a6c1c885370d421b9440888150f761efc263856108aa3acc0c880faa8fb12ac40cc6b109822064377547b8aa2462ca3cc3af214d51de21f8c40a8d714f42b740c3818651aaa3ad18b232f15541d79196a8e7206c18d547183da0b92a37c5df0c0d51b632386f0a8d7))) (q (q (ReplayFast.packedGroup 6 0x4d4aa95583875a52323bdc65119410b5616a838485170e9417b828b0ef556060328162aaff0ccc508557984c20a8c8f480d30c8655e4a4e47358f721cd2abec2a905461794abdc067043d55e68c69198a8c7055ca3155778a9e51b232ac6330ca955d6066827eaae704a418f55718aae493aab7c39d065a0ef2ab6c159037d55aeab58341065a2baaab5ca03065626e2ab4c38d0dc9559e354940a851b0a3437655658d52190c37955638c6a0a0aab0c1f105c9557e09182e4a803154ca00555d8df23ec2aadc06300d60662aacc18d0381555ea908824aaab543caa9d18d03694f26a8793c9036955460ee9532aa5f08648f45439874650e28cfd199233e5272a32c51928c9543629791b0a873202c40b950d2a414d860a2936086d70e34a9783be86071a34a1c428d86d60a34181554fa3261b9a8ddc2b72375553627c819aaa7703aca9d554b83ea048c17553e18d2a4f82aa4c69d05d1551e08e8125004955161a2832f1405550e1a1832f15d555061d0834527a65412a9fc343068a26e2a9ec205065640ea09bc37f06ea04daa9dc0e9004907ce0f9809f04b154e608d8024aa6f0b9c174804703f91ce639c8786aa6b189c5b15533856e0092a98c045087504de8ed813707094d160219344aa5f1e04a96d19329f14c2e036930aaa5701b410f552985720e12363c5810afa1b1a0fbc1f70505549e9e9924eaa4b01141f746898d121662a91c06704350a4e1b5829284d702a413542d385a60e12a90c7130779547e3028678aa3b0e840db551b87660e12a8cc761059d545e09a8551036952d631294b4aa2b07cc12c477d84ce4f1a3b1c77d0ec53e3615a8f8ca9e30e5c0d54655872a07dc13082808ca7194c32a8598a84b0eb4a12547fa85e51fa7c3c40b1f0d53be20894eea8eb172ca3a541d8a9250729dbc071276d4bce20892f29f1f105c7c7537b88224dea320c00b0c8151b61d6946ca9bf15148e0422180ea08822d5c5ab29e1122e02a94de816b0e4405a408d811a122a244c0e5091121162478844a07300a481c54ad867a52b2a05c557281550e61ca9438a50b104c9425249846a4922a87c5572a1d4fae1d493eaa73b00dc9ce53bb80c24eea88ec5af22393c1601a8f04a78301949e054a187265282969c3cf25a51f4e02f87d2a3730e348dc5167a2ce1b3436890ee88c716ec231532780964c9a9dfc24b277d201603a8804a587012c96155138a6612742b25511902e1c4c915550f875e1bbaa83c20f25754fae2a793eaa993153c1d186b12992541aa86c557231e462c0da82f90ddd542e2a48562817b0e6405e5509872a031c8de851f035d541e1a283c0a47f48fc0da55058aa204bc0da55038ac6540639b86eea78f0ec49e354ff8a1614241d186b129021bbaa7ec14707660c52a7dc1c3009953e61c693faa56b01b495a44cb8a8206b2234c4cb0e45118e021827d04010c2623184690a590c1e1848365060d08862f592090aba08840e054f78b7609ec0fe54f580ca04140c18162a9e71384362528b8b6e4a2aa78c2c903d553be03092f2a9db47f4a7152838012486a104d283041153ae03580ec8cb7175c030865f0cb553a611f94e0a9cf090c0f252df88fa4b7a978c67725e1539623f9286a9c716841ef5207a40e1b9aa70c04329c107962d781e4a9c316ec13e81fc8e9716ac164874a8fe317543f851a5a34a07a2a6fc40f07ed537611b81730105536e2688974a96f089c03f54ab8ba219a420b82291f1d528e27d84f707fd52762ab81b6a90b002407654838f220f7aa3ac59d045e17daa22c06d01d94f4e8c883bca74f155ca2e918d249d4e6620993988e4b026c305400388aa000a0f2c6770c1102d608981e48007102c01884a31f0e1ec4001872501694c5e2ef8608a537177c94d43c3878651d43ea52df8b9e4a1a94dc2430c114a462c7863ea49301549d351eb8ce6178490c465b8cb608228e2c05507f146fe30a9294a36b0c3c36151098b0e18fa81cc05102d601ea804c3df0f1e01fa7a1c54b04b53b16028816b262d3a762ef821c9cf3027430284369c534a4403f4be787420ef2555c09d04a518c6107834d04ad18b631686310b3128560ed81d90545248e0a981590049248613382a8908f0f341e8846e908b14cca4e48198a92504c39b85628e670ecc2ae815b03811c262c4857d0d45192e21d84350bba4822309c3b3028e06f2257c55d029206fa256c55d02920702159c3ad0ca2467213bc3b302ae06f212dc1b703f31cec2b14185a21239e420791288207072c41540b18832105c74540a3a21e399c20e911a809b028c081825b1d8a071c4e2838b074207e40c2853f009a49140d580c9072e285431591b913d101360818ec50146071c0268a150192286429c81f9030a3d1c1cb89e92906205c389825b138a0e2c1d091b5077501360878ec50146071c0818a19074214dc026855109561a5440c404d81623b1405181c702062864087804d142d097e10782a68163040c12d8ec50146071c31589c4809b10fc7628555020607e40c280a3038e286c2ac8537089a096c4e2838b108e21141d0819f290a2aac34a93fb101620448c7918b0ef21eec377919927ce12a425684af098e1aa435786430c960f643e58733016212040dc8129027613cc026921b2442078e2be85870c7e19e2058c43f0a6e09dc05880af01a6) (ReplayFast.packedGroup 6 0x38347d3822f1f3159ce20d9106aa97551c0d542d7872a07d4aa582d705c959c61e985950b1659be36184f2acdb076c140566b8a6614c45d855a9871a56a2b34d3a508e559061cb95472aa2590215bc4b1056d593eb279098a4e316dc938863eaccf16c42da82e6accb597c1f456638f521e1a16bc39505ad5986299853112bd540e2a49502acbf0e5c0928045034d4a462c09290acbb0e5caa882e905ce075caa3565b8a8211baa92c1d72a49596621380f8acaf0314012535f8b764ef215bc2b726bd44262be9108ac8b027407c5539808254e2a92c1d9049d41868939145082a39da81bc5b907cd28fe2dc952485b359141a1832f147d07e62a581f903690b4e16c82d2a00f15142b14e2f93560cbc4d64e25a06e389411482351c5d3896712822f200d40de81b8e83044e4182b2ac5c50bed4116b2a903b208a08dc7155655acaa38f41168e32acab08bc115906aaca70adc08d810caca3052427c84eaac9f3a8c22c9076ac9b1264a3b5533872e476ca998384ac9701a407c558b83ae0774ac556498bfe0fba265c0c90995562e2cb85852b15591e0e48840a39f53e41c691ce8e77464c8d941b78aca1cec0db426b872e163c135861aac8b29041988a82ac87220c8d9886eac8306bc012851b0219096e2a583a104b55526ada9548ac7b14d4b1e563f871a4f82b1ec38d29f21b9c4e5862b144558ee2a284d2ac730e4c590519fa316463c13083b1233d58de2a88135037158d61d191a329191a8e2ca85830d4555c604c80f88ed3071cab842cd8ed20b3226bc4d723e107ee99381fb259a11cab19d1df0dcd58c62688f3cac5f1a845fe90c2ac5b4b349e681a6ac5716fc34f4bfd8d2e2ff2b14c5bb0401579eaf38aeb15c20c8c57b56278cd64282066c0cd023e069a344d1c70d1214b2b12c1dd0042005c0af831eac4746a41ad4095869e07c404a824ea863078457b4293840a0cc4149943080e3086ca918071032d58860698612ac3f1b14862561d8b6e1a92975d2eb0635033e2a0811f019d561e0a09586ac37468c9f55619871a0c8ca0a9617a36e2032b0ac22f209d04f61d4813ca7930ec49e44bfd8d2a2ff2b07c6272c1d584e1c482ccac23189c8dc40cf819e06a2289c38d0dcd04e68c581390a264f9a936c5e724d9583e34b86e28dd30e4437452f58b124bd2ad6c3af2b5a5232aecc00b0036049aaaac3b1041e0ebc2ab95072aaa0c5a3afc6e305831d7c38282c104e14ab68f78615255954d6aec86252a695766aec8b7685e71804179560d8b7618daaf9d60d2be62f7ab06c33906523042ab8c3af2ae1582e15e8316ac13083c1d89578ac0f0ac41655605841e47a61d891e8a3ab0e8c8ea5603895a1b12b00d18f2316467aae5c69b0a72044ca1f47e38a9e154c64e428d871257c209ec54f2b9504e6158828c800b04f4002813883df07bc04a82588d231a443f155ff8cba42fa3bdc77b178e2ef63228bbc8ef7191c3bd55fd82624ac2afdc2bb06310a36359828cabe30e8caf855f98efe57de8c5948c899b09442668256abeb17742cc55f3865e2f42af8c3390779561e15d950681530a6c05444cd807a1332958c3a90d764ac49f554fd8c26051cac394fcabdf16ec01e81fea793463c8c593c906fe467aaf6d1df291957ae1ce83bca33f0ebc8cf5517874e545a99cd3ff28b9012e0259338abd316c434f55e7abce2f4419a8c10abcf0c941958bdeabcb148c23855998d665662af1c3a323c557861c58272abbf0ba402382e6aabf07c4aaf55db8aae0ebc0da549d875e5272abfd57f2bb557761cb943aab9f573c01e82e4a73b10249ce557faa8a55faaedd545182155c61de91912ae157663158c9689af142c26b40bf84ce02fc9b955d78b6a16c417555d58746154c1de918327cd574e32180d3054d57460ed81d905494b2696486e2a81346641d785572811573e17295b503f957362dd8638ab971aec37952bb85324aeaae4c5af0c12571e2c3863882af055c0a88024aa53087c03882a285fb0ea42ab950f05fa06d230dc6db2a51087e15482a30bca087a054c0a90c3557163e384d2ab8712c42965561872e0494ab0473f87160efa0bec73f09ce05f2ae0c96712d60092a40c54f0d764fac2558131290156fe8e3854112d556f68ef9582ab7756d49d982e4a793155c1d793c8ab73202c9fd55b78d664f829e4d18f23164f22adac2e50b7e0ba2ad9c3b3062d56c61c9827325921ba2a31c3b328c5546e15a951aab5f0e4c9fd55ad90461d04a8255ab8c0a095aad4c3a3077d0a361d2918b0ee20a3439855a78bbe484aad2c647075a466ca3655a388a64e7214ac3ad0c8e0a52acfc2332089561eac383188a1f0d1443244c18a1e1ee4260523f8956154491f5447ab3e4054a238e3cab3f567c11782352009566e2fc86788f5b154c3d6556baad6566c57b54958296525216bc37f05ae0a02a9fd53f15ee0d1c50851a1874a4682ad0ce47209e089c80f559f9c4208a47155575872a07d4aba559d8b16164432b559b86620d1c50155558d5204a4aaa55998d6230e2734c40d1cd155e61d79578ab2f0ad418a5595838201ac0e15593872a049406681a6ab23202c8c593eaab1f3e6475e828f1f5556366598d5d046e359aac5c69d05cd0bce2fd859885170bcc14555898d3a0bb2ac3c5e900da0872ac2c5db0d85554e2a883af27d6)) (q (ReplayFast.packedGroup 6 0x35aa67bc16d06265b2c2f4823d1a2a360a189c4150b9201540b6823d04460c4c6ba8cf71a224ca267bc02d26690c4e97c816d06261f4c6e38cf702e6344c3688ddd243f139497f4cf7882a015497486630dee37823e9c6db2db50c4e97c8d970626059c0bc817319ee487c6864313882a1724111930f238a13240b684150fa63434b6386db0bd20c4c36547d389921b6c3e993371b314be60b6823d25f21b4c6ba52f9844605b411e841500aa00b499a92f8a5ff1b6c99b52f98b924ca43698d118cc634420b6c16d1a8d49f636d89129ab314941e681d70b82147c36e852b24da356468586cd1aad306e23180fa82db48040b68cb29227179c27086c082db306c93e8223122605b2714c6dd2172338c13e95cc922710540298d0b1ada1b3471489131ae149f697c865f0fd2306c2e5816d0446075c68592ff079a1704b65927d267f167c6b6527da4fa1074b6885f6a4fb1b7429585250a3e367c6dd926d24f94bfe97c875725ce306c11192ff083a106c6c552ff9abe014c99f52f9844605b460d85cb00a6082c17886db1a1635b43668d711aca1b0ca798e291ac1342e36d8d0aa5df5b2c02986db1ac238a46858d6c9c53167c3668d710bc235ac9798d629b5b1c5c93192ff2531342e16e962a983705b41248d66979710249d249138db61b0436184c905e24bba0b6c16d2402095a0b6cd5d02da4804292837d070214a40eb85b52bea244c2fd85db0bfa0c5c6858c1b09d22f2c6a586db06ee0e040c3954898371bdc6d68c1b1bc71ac46f14dad8d66378a6a5d26913f20cbc5034bcb9796301c1948bd49a17075c2da95f5274a342a489c1d70b6a57d4b7a8d5d02da480436e86db2d9616644898d89005a352c6a6c4191b3d352e11186db1a965b643604d4b9a9a014c6d68e29253d244e6a5840f25f235c41c0837d062e088cb7696f70c0a1acc48956f78dee356ab76c2f70d624bba97ccd4b081e088c36d86c10d86132427282f11a9e4bbe97792989a97088c36d8d4b0bae5bdc6cc86c10d86132427282f12dda4c1497c91c4adef352c2eb8223253e1d5c3cf80550d620fe42098d8aadeb480465955f58dba1b6c1e795f4ade71b7429585250a3e36646c483cf24d95bc6a7d8d22addf009c0148cd2a69b1b4c6dd4df78b82371636d869c9a931b4c6664d158d9a4d646c04d118dee36125d6c6451759341e22c83de995f1b3c34e8dd08fb7105420d8d8882db0e041be83152402088c292852904ae561465785c30bf617f42ec85dd09e605b437b8de282db37dc1c1837d054a0e0418a8d5d1ac205b468587db269a341a3edc2f70fb6307c1fd86471a2105b61c1837d054a05b46838d5505f213441fd8647187505b604287570f3e05b468443fb8d622e3a0b6c2f709a20fec61d816d0c8a33fc9818dc49a171bdc6d78cd19b3a103c6684caf83ae0e041be83152402095c2da95850dba1b6cb65859904ae149429483cf09e60e041be83151a9234546578d0b199e36b42078d989a17246c17b82ff1a1532be6578d4d081e352a6a4c3cf07020df418a8223081218146a486f71ab6149429483cf09e6378c17b891b8d62246a6a4cd491a1635dc3ed8d829a2b149429483cf09e60e041be83151226253c35d8d831ab20bd468a56ed9986368c2078d8eab0b1b6cac256eb9b1e105c6d856e9add235dab61d6c31b061b4c6ee56c38da25b0ab74c6d31b555b9e6cc96e58da235d2716c4e31c595b8eb718411082e3622b71cd9f081a362ab70cdbd2dbf1b446bc56dd882236c2b6dc5bf0d395b662728da2adaf15bc37c56d59aba1b446b85201848e092c6b38d5d0da635b42df86d1240235c2b69cd6b0cd2358ab68c6691ac25b3e2f18d6aad9b15f436056cb8dba1b6c0eb83cd0b821662b64c2890cc15b1e3688d98ad8b1b4c6eb56c38d9a3602b60cda51b22103c662548388a61694a4184a6ad3b1274312969cad7f17642f2825287f7017c26883faad7b102c22985a507ee00041ef42098b960822370c3a30a6a1b82b5dc1c1009957ae19795eaa5d300b411b85c925d24ca2b5cc0c908e55ade112904ead6b0bc432f9304a96f00aca5b52998bae4a62b59c28927755ac60f0833b20155abe5b8862b19215ab63ca83e2aa031524a8055fd81960a0aa85c2b12bf91b861c6950b2a061f5c3ef91930e2655a436783bc88a3200cab443638d2a14ec255854524821f543eb87b9232612f437286e106c611443bc56ab871a189ca2c873ead530c8c1dd56a78bba0ffaa4bd4150d36525ab52c3af03715a8e1d69502aa0b071ca825637874e58daac3c34d2b0d1f8e2a487e2a8030eb4a0045ab806616aab50c5b125355a7e0159010a797155c9e5547d8a9e51f2a21c39928851ebe20587ae9f2701ac7c9475180c21d42b4ec535240d4fd61d193f4ad370e5caa3955105d95a661d48b84a46b152491a8562ad2f0df42965695839221f2b49ce5d082e3a0a743d14b222a1064743569187261b92b47c1cd104d591e0e59646ad1b0dc418c554f871a553ab45c6c106355a2640c8b3a856f046c15b56879c72089c820503d9c6a40f41159064aa0b0e84a82568580e61012b41c5eb0b3128fe2368a3ead0315f42025501aa021592b3fc6cf2139491e1d19246acfb490c1e0566d83ae59b2b3dc7e5086d0b4ea2382d31ace32ccb3cc22f1a8d59de1d19236aceb) (q (ReplayFast.packedGroup 6 0x16d423e86dd0d7218dc6b4870388a6199c64546b98b6a1e6436e86db03ae198c35c845308aa35a404094e119551ae66458c6912b617e42cc42f785ee357a355c05b08fe4da230fcd491b310bde67b83c70f32020436e86db03ae0bdc01a8add0b4a1ae42da88b108a62bec45488a507be16643c685c30bb2176c2fc8b0b0cce187c6ed86ab0e0522c635c85b515ba0bdc67b87990102075c6e286dd0db636ec66f84bb19a622c431285990bf22c5a35ccadd05ee00d467b879901021ae42df8ae70b9233e46dd84bb160e18949b74cf9a70647cc67c4ae79b66374422984bb160d1ae656e85a505ee00d467b83c70f32020436e86db03ae2b9c67f8db308a622a445283df1616187c2cc878d0cce170c32f8dcf0e064a542f08d511ba61ae49824cff95ce2b7467b80811ac6114c3358b0a95cf2b742d282f7006a1e6436d86631ace17242fb936f0fd612ec8fe938319fd2b7617b8cf70f321b7436d8ae71b6a16ec31b866315ba36cc2e4936f097633fe34e8dba95cf0bdc67b879901021f4c67f8ae719c212ec57f88b11ad2020436e86db03ae53842dd8cdd0b3217e431b4ae78102115458384bb1bae2b9c9c58dd099ff33dc3e982f7010233fc22a8b07097635b267fc2f719ee1f4c2e4810f0f3202041bb838119c23c1425d86cd0f1a2c1c9b792630d2e198c2488adf1c524a741748d791a8d33e62e4866b265133860408dd729c2338266fc69515fd0bde17b8d6299a71a545834ca98062341a56ec6771b7d0bde0408add19ee1b7417b845308aa32a42da8d6929c218dc655c67719c932a622a845301020b8c6548cab01020b8ca708d7d2d8a3732655ccdb19c21b4c66e4ca9810232fc16d85bb279a031c66f42f795ba33dc040851f160e0bdc16d940f27990bde34a8add010233dc29c879905c61b7465482f71ba217246558dd729c216ec31b8ce10cc63e3a655c5a10b9219ac2fb87eb0fd247f493193832d7a000423d847907f22c16255938d23852b9e6ec847d16090bde6c0808111521b7436d837d0702075c2da85990bbe176c18b8d571bba0bdc5734add99ee020467c8cab15ba2c1c685927899570204229845519fa53846694add99ee33e456e86db0d3a33e41f8879901021b7436d83770702075c68082e91aea07fc008803d00861664655843719a64e642ec8cfe95bb02041bb83810b7616fcada8cfd1a02114c583869b15b9120e24187789af75aec68e4d798db617a48da4d7595fe1a6c56d4d4d8d9a35b265fc047274131e6115929e922719443238c788f3310243cc8d752446244c65cccb90826103c6c54cb9997e102c65c49138f3210246ba9223122632f665e8d4d1b1135d620493a519ed344e2098d6299ef0204295851f08e2538423747db8fb632f42068cb8979749ec65f84151b3d1e664898d610f32021c4898bcb2dc633dc03280190812020436e86db0a4a14a40eb8d130b6a16642be850524b534566d28d139b22102c6d947998812020401e80a106ee0e0468a8d130f32012a68ac0810812244c67b932f06ee147c0d54d1388120204489838306ee33dc9939223282e18346d196dd1b8133de6c78da3081636c2489c40919ee244c6898d15010200f403480a11aea5bac0ca831d2dcd35d64898d130b8213c23ccd2ed0f313456040803d00d2028411e8d91264e50bc0254913862633dc20e89132d9635d436886cd1a2a342c6dd4d758a4a0f3c0eb851f0dba14ac2e0926d1b79244e36d8d8f1a92244c6cc4d498da21b346ba8d0b1b2d344e67b8bcb197134363668ccc99ef0c4c20b8d628f334cbc0ca82e88e9f075434082ff0af61d6410643139ace08f60eb85b52be905b636d85e70e9d02060b680810812483c67b4081810208f41898d9e847b075c0b687f30b7e0c4c11e823f1b664d346bc431382da02040eb83130b7e1fcc6b04313adea05b411e823f2402088c0eb83130f3233dc2f587f32d96166c6898d490cd617dc3f587ed23fa4b9c6578d7529ba34326a4cd911a1e00b422980512011344e03a85eb276217ac03a843b243533de0408d60995f00b49c147998f3216ec6b447998f3202040b6823d03ae5ba43f9c6dd0db60f3cb414799810205b411f86dd0db6075c6d28dcd079e17ac2dd8598862705b411f823d01025bd42e196cb2402075c18980810dba14ac292851f03ae1e642e38d611ae235a41e785bb24d91e660b6823f1acd0c4e295851f0c3a11bc2e182230dba1b6c2bc8453062654542cc83cf086e25122bccd751b221b4c6cb43138a56147c30e846f0b8615e4016845307be1e5c39083130b8e1e646d58ddd25fe13846e347998d2a1a5c5f643139af6369403a808302e637049d88d0e81030204900816d047e331411e8cb50db60c4c369869d1999174e3288b9c862705b411f92010102331411e8cb50b7e3522040c3f102da08fc9008313010210249d296c0810305b411f83130dba1b6c04085c30ba6173c6e98dcf0d86083c330408182da08fc11e83131af6015411180810b7e17046e88d910d9e00b46e98dc125fe132427291c50f32343a040c16d047e08f41898d7b00aa0fc411186db0a4a14a46578d91005a37146e886cf1ba64bfc26491c50f421c8404087f309ca05cc6874caf82da08fc11e8d7b0db65b2c2f48caf1ba50c4e0b683132d9617a467b86d30da237dc6ee4d118cd2) (ReplayFast.packedGroup 6 0x32be1e783cd1faa102c7ef4cab883639a2638c2b5072a51c258bd18b28012c2e69487991fd52bee1da81c095cf026c21a497b879e0f3473c48b1879a3f1a3e9c58b0b2a1b023ccc56d0ad6471a3c7c09d0c111c0e427848f10a51ae635c895b093a25ea35cc48f092e25ba169c47d05a50f8e25d83e28bd300e4a9845c1a15213447a844a3883a168401683df0f1e128a2dfc0672659128e027841d00fd0f862d185f686270e4c31385350dcd0b8ea06960284673e9c1198f9c85bb425c119906885a7102c97e95a2847b00dc1f040038006358a116cda708fa3752068cd47045a3572040c42326ed000e00185c1010249cc6b2408185c60c4c1718d6103ae000c2e087f30946356400196cb0bc63444040804b0b7e075c2e087f30bde08f429283cd0a3e1b74295926d09460b7406885c30f32014c169807f25ce1fb499f85f689470b8c251831386263582251c2e31ac2000c2e083cd0dba14ac292851f03ae49b4b6a42e38b7e000cb6584a30bd21b741e686db0b824a542ef87032b1a1f4c1718ddb0da235fa171c7d31a22000c3cc808108fa1ae496f8b1305c65bbc452ca3f0cf11f4e06880811b9a373ca70939919b91c0e04080030b8232fc02582dd0b7e1b741e686db09464a54b6585e90bbe4a0406880811b9a373c67d8d2d29c205d49428cdc8d730154068939925e6167c67045bf81a2020466394e101f5128e65980550946198c06880032d96020402587991ad2351ca7086b919b2113401385bf1ace344411e807f0e2e197cb59865c8b7f351c33185d91ad611f46b9937f0abe1bd2251c0032d961e642df8d671a8e17646b5847d253a1e743d984a31aca113421592228b7f16fc65985ef07e2000cb6585ed01a20204025879900aa08f438187d300fe009c66c94e11ad11f4e38b96b51b591c0e06880811aa63554a70939919ad16fe2df8d470102000c02585ef047a5b2c2f083f11ae21b449778d5c85a717bc00185c1010200a416994e1217233f43688cbf1af90b4e00185c10102009cb778cbf05a516fe00196cb0bc202040258ccf0da232d416e8d0c8af311fc23e8cec85a7337467186d119b508f603b838306fa0b4cac640d180061f9404093270a56147c30e80d108e9000e0eb8b17114a1fcc2cd80750bd6000c11e87d300ee1c0c3cc85791b2200b422983df0f2e1c8490792090876138c687805100fa05bc696457983ae2c5c45287f30b7e020497d8003047a1f4c03b870319ee1e642bc84531ada22c4ac6830f24fd22c657d86cd087649f46b8461f839a1b822bcc1d7162e22943f985bf047a15e458b88a501024bec187861e914b357c38180030f321f4c58b823d1ace19ac65791fd0fd651d46a340039ad22b9c381808129c222c40eb8b170b7608f400188a51b212b9e6af8b17047a359c3e9802d00ee2c5c11e8703195610ec67b87990b42494c3c691fd0cbe1fac6388b0b0d722b9c3319654961731c458b87d31616354c2e5805304160bc4359816d21712c2e58b81d70fe616fc5854cab99ee1e640408afb18e32c5c11e87d303ae359c6b4822f0b761fcc6a347d380061f4c11e8d608fa71f4c58b4c69890233a258bc0031ac11f4e58b8d670fa632ca573c3cf0dba1b6c0eb85bb2d9e16623e9c00303ae2b9c63487d3079e1b7429585250a3e075c6e18dc70b761b349368dc898d300f43818cf70f320204292837d0702109c18e8cab18d24b94b5d92fb08aa341460a8d1905fe34da634c03d0f320204292837d084e4b94b5d8d2f29c2335258bc799162e31a46388dcf1b8214941be842726b653ec6964c718f3214941be8c711b2a363c213935b2de131c601e808106fa0e0463892fb1aca32ae0348427063a02849728195063131c63818453007a0f3c67b879901021b7436d81d71ad6178c2cc85bf18e2353c6ab8069084e4cbc7a08cf098e301a4638822d1aba35942138ca9832a0282638c5cb0bc619ac2ce86dd0bee1fac8fe938300025b241044c69962e0f3c36e86db03ae331466485e30b3216fc66686cd199e49f46614b1799661e643818cf70cce190c30e8d5f0cf2114c63884271ac92c2e6eb86cd24fa42e2583d4fb1a392b9e6c985bb114b3524b7947038006367c11e8db30e06000c6cf823d1b660f3c36e852b0a4a147c0eb85bf24da342cb7047039b761b346de927d1b61000e0018d6285ef1b7495040038dba000c17b85d90cae19d46b942f78006357c381845308aa0bdc04088a529c219cc67248a59abe1c0c2298d6885ef33dc35c8dcd05ee2292381cd6719ee1c0c35c800307e21e64040838306ee229417b80af050a2b9c01e91e503f92b9e6b484370cd631c2452c6dd07060df432b865d0bca0a8a381cd6700061c0c331879905ee229467342f78102206c66c8d4705ee08bc0778cb2914b11fc81086aa8e07000c6af82f7114a1c0a56ec5e50cc11c0e33187030f32020436d8d691ace339c2d28ca910361e346a39263045e08b494c8cb31aba132491e93532501229600186731ae51c0e02d847f1f0d000e6b58cf71abe11f4001870319ee35a435cc6dd2c19000e67b8d5f0d72198c4528d5f0102538400188b188aa3362001cd5f08fa0204a708cf70dba16ec31f826d000616843cc8add07be47f445840038006337256ec08129c200c466c48b188fa1e643d884a2914b33dc6af86790d73))))) (q (q (q (ReplayFast.packedGroup 6 0xed46a48613095e06f428c821f29ea4daa6a8c96b0b22162c6a8866112b6039c4358d5312d61c0e38181cd0a1d354e4b58d510c86162c2c88661076a039c9d781bd0252143c1d192350a6653fc4b24d519aa6123c4428d510206190c8cc881d232635440e58d530932013404d80fb018e46cc4614d539aa225ac681495b9aa6256c24c89489aa7123c24989449aa325ac3218987075e598491a4987910a123c44147abab3a0f3c1e689870cea443c898840f1d0111a632187d50fae462c3d586f10dd60da41d1892d127624bc21f8469090d353e2c8858b0cc122c607388b09a93039c0e14d45ac66466269cc5350ac21f5c8c98d032c8651dc0e588c29a5f0e8439f491b8d66246a696c003050102c605880a29a4748d48cc8d228fb71f6cb604d23874621f225bc4b70e45343e001838306ee0a02686c38d2969342e19b8ce08207342c08188429a170734b4a4d078a66152c0e5856128ee24d43eb88c3232650bca0a88f29a0724b40e58882930f0f3c1e68987030a103467bc4151cb5261e1e783cd21f232ac894498592ea04bc4294953881233da4a0d2430779243e247856490d7026c07c4865a83e47c2287c86b1259007e00f894088ef160c2ca869c803f0e8c432801f121e11dc2c185950df20e344c2869d29f23cac40b81210e26143c1dd491d879e15740a487332ce1236607388b7818e03da352c0c723ad13be094817e803f0afc23b85910b06008c00c80110b2a007c4c286a50d3613bc093895319e218fcae088d91e4d13be4c2869b0a720afc23b83cf067253e4a1f881105621eec387891d2386340c45b89870d52053c2774d0386721b52680c699238533fe0f0900a99ef141c65f4ce386721a5c1c691f1287e205c1b2952092a7008c008839912a525ae1e883cd0a8203242384953818e049c0d348658d2a261223bc95310ca11dc67b890e88ef043c4b594f10a3e1464adf89850d2a15042ca85830d3a0e5c0d3895310ca05d42c880c711b218fc23b8e8e92d7254c432810f0b06165467185190a3e1504adf89850226243c1cb869d0d2a25aa4bcd1b717cd25ae2c88583034e031c46c863f1ff511de087895310ca2614089890f072e11dc4b585910b06069c06380ef0c7e23644bc89850b060f3c2ca869d0d2a3b9c8aa847f2279338e087895310ca26140898ce299cb0e8c6724cfd9c7238d42298e3e99ef044c4c24ce3a9e2243a4a9c10f19c625046788953123a0e741978cf699f71acc2284cf792d614ec674898492a733c44b5853b0b2a22dc1a582b5072e552245bc9410b060f3c2ca83cd121e1a7c19c869723e2204438786d90bde33dc0ca834d116e17d421b895299ef17bc1e783cd21b243342068953013610da678c541298933b617f90da99d31a54a284ce5871257e4af84ce3997e1f4c4a94ce187224734a0a4cdf8aba5942482c695120933461c6956e91b318ac46c4b0b891e51da11ec23d238d241634b8904847b0e041bb80031b9608f466f8cd1000635141e68d9d1616340a668c0031a8a0f3c6d7837d079a06440c3819319a2361469c82c52d7613e46714cdf85da064c173423d8d2a0f346ce85a900060ddc1c08cdf120a0b9c6728ce109920f346ce80031a8a00dc1e78daf0b160f4c11e878d0f2e498c38581eb04464a646ad8d79275a13ca672c58b0b2a26043608de299c7162c2ca86c11bc62422670c3cf1b5e0f346ce840b1b7d337e0018d450046004415f82c9024e340a669c3d107a637842964ae7a326505246ec7370ac121ae247892e8fa70f3c1e68ae68f1f14fc3c78cd311ba18142f7856f254a15643e9888f10fa21ac1d1834319bb1ac4a1b948c8fa74a942b785590fa621fc66983cf079a1e3c21a88dd0c0a008c00c809b02be217466d88430d6204bc7bd4cdb871a071c4178cd7868658d2669ccbf0a7e4a94669478f91ba162c2c183cf079a181c3c7843499ab460431c48e38ab213a246eccbf11ba249443f804d27c62524471894d12df50048ef94f891bb0f3c1e684329197232c4b7862b11b9232e31286271195334e026887e8b8317048444ccf8ab213aa662d08d201e09bc7504cbf879a32fc6624ccd876a12b242ec85d1276071c4474cc5879e4222661c5d1271d32fe84a840b20f12c2e25d82c9120922c61da81c290ff22c437b8cbf079e0f441e98d391fbe3fac2ba8b0b0a7e14b42ad887e96170f3c7ef8d390b22162c011801907a216541e984fb09ea14fc29686c10ab6400c32b815f1ffe3cec23e94da916314fc45885751fd60f3c7ef8d1d197e162c2c1802300320f442ca83d30a5a15642ad887f09f61b0434e815f2006400479d84d10d2a260243fc94910fe11fc23e9408916334745858d1d11621e641e783cd086a10cc9e893be908f14f442348b18f32198c65f855f079e0f344588b0b086619dc33a8fe71f9e3fe47c8803729052c2e3cc8cbf07a20f4c29f852d0ab2253c3e986b11fe522c63cc83cf1fb20f441e683d3161622c423e853f0a5a15643e989750d623f4a585ccbf19862c2c7f04cc387a20f3423e894919861874229965b12b5330e1e783d1079a0f4c29f852d0ad6156421987d312ea19dc35890b8997f330c65f83cf1a4e102c7d14cbf998a330c1e883d3197e15ac2b6852c997f0f3c65f8fa2998b32bc5858ff499870f346918fd50f323f2265fc40b1fb1) (ReplayFast.packedGroup 6 0x20d2287c87d0206004428787d52316543c3e984f90d6224ea287c87d0aae040c28785838dfa0042287c01f126a49044b5850e820724942c1801f0f4a1be40814583924a32fc00884f70b051e96008896b125a249465f855f093213f448e8d0710f91e6607386128e071eec3d246fd89f61e3a2c8c6b10907153c25585310ac21f548c587c10dde1bac26983690905160e49d80110b161654a6686c111e61a8c49a86b10d3237743cc917a8af31a5429c947c87a3039c1da920c845b25ac4ad41ff871a1f9a00cc55d116100460088019003e07fc492861f109107fe00c8952820732bc7d14019802200643c7856b03fe4f444b5879906fa0ddc43f8f47045a040c07781c30af108b62c885830c7e07fc1e78949112e08b46da4103879e0f3441540198f1e004429f94988023040c00880190f1e10c40ff867d03fe1e3c3cc837d10fe0f4495f85798af226121e8c78f0ad615b421881ff0b22160c1e883cd01de19e43d591ff0c7d040e081887f0031040e00c878f09ea1bdc0118d230a7e261442391c680331be400f80110032340c4b58703020610c48a6410383fe19f200cc01f002202747d8858b0b0618240ff8019039a250c3d79171114100660ff886710a620bc322917080230064008801f0206217437e47af9286191449746fd8dfa10240ff858b0b060f3c1e6843712d6182435c822322623a048ad910f21d200b42e7817b250e191443346fd92f625ac3818e8121d205ec37e834310851bf64508345105d040e0088019079e0f3437e885d1faa3f7c70f87af002210241e783cd020610da3d7c02d00aa07fc7ff8409079e0f3433184371fd611f496f8f870f5e08ac1188e9908a63e6c7cb94e91ff9217600886f88dfb07fc1e783cd1f663ed47078fc31f7e00b402a86fd0cc610dc7db867708fa3ef422987ae820707fc2c58583079e0f3437e86091ffe3f547ef8e1f1fd6231411185cf005a4a1a008c78f09ea0064081801119d6211e2c585950ab61b0444288350d622172011c51f0a4a15ca008c5830b2a1a743c78023002215b43cc838106ee000c173829b824e06aa081c5830b2a1a743c7892f10a625cc1a286951b021e6487b40198b16160c1e780190b2a0f34465835b06b20ad466d8437086a040c33b80f90df213d42b588470d3a34b41d980e703821e6410e812906ee000c176810f0536220c497897512e60e8ca7f869528f90a6e1bb886f000608f414d8db49a5b21fc3cc89851ac6220e0ff83cf110526166a4892e82070f341e7843511960d64696898509ea007c0818d039fd62314370892e930b232c1ac83cd079e10d46968d03110b008c00c815f1fd63cec46289851109340e011801902be162c2ca885d0d82340c69c8d4990a6071c4424d398d6220d2696c733270a348c00f4cdb9196162c2c183cf079a182421b48cb92f61bdc465801f12f6088c20481ff19b6456c4b586b899b70f3c1e690a12126421466d8e469197232c691c55b19d714fc2b948cb92f6088c2c8858319d6348c00f93d112d618ec46590ba9a4710240ff83cf079a040c7ff8fd51fbe387c01692df1fd533ae4bd86f699b700b496f4cd589a23e8265ec54928d931a6063827e929f2374a094469a06211a4112959e8e6f1cdc920494d9116152492049458a8211c2462c1ff079e3f7c23e8ffe8e1b1c3437348c384de426244bc9450c562312441cd6108fa35aa437c3831a59213e208841d1cb120d60ff83cf22be45e423e91428af320d42bc8db9090a33aa41ac1ff079e36a46348d9e905732e465e4715819611c223bccd50c6d08f6b43901083ff07fc00f84770a7e1c548e3800307060ddcace8643047a19cc44b8281108e21f4461892d23321f6e8ef91b2847b07fc00f853f0e2a08f223bc8970fb508f623b823c8fb71f6c0ff801f0a7e1c548e3959d0c8616442c183a31056071c9e8896b0ae621bc31f88832c8619d4315880b08ee37346eb918b0d9a1bb2415c1ff10fe007a3edc7db0c8620ac8cc881d23261f6c0ff801f27a225ac41a91b3109d1c563ed81ff003e1e3cace858b079e008c00c8595079a15642b5855b02be2534360887f1a061c5441586b122be44948a18cdb081625ec424471583fe007c3ed878f0ad6156c2ac80230032057c4a6858b0b2a1b04681887f0a86190c4a7880b07461c52681c87d108604bc3588f82929f07fc00f855b038e4f444b59642929b07fc00f855b0ab21f6c42e887e91ef14e42558113292d1f6e3ed81ff003e53343c784fb09ee24944a688f7129e334e358854f27e91f6e3ed8d02847b08f466947db83fe007c29f878f2b3a0f3c1e686750f320ddc3ed81910355340e0ff801f299a1a8c1e783cd120a448c8ae840b2281225e0ff801f0b22162c9f186608f57471c1bb8383000609fa234d03b045241aa14dc8a90c56225a0ffc1ff1aa225ac32196611a9e11a41da829b1a9111a60819677246e0ebc43e429b9aa215244b586430ac21f54234918b0aba040c69141ff9aa215244b5959d0c8616442c586611aa6034c073829b1a063e8c69c81ff12f602643d5804c9a7350bc69c41ff8b060044a2181ff1ab24042681c54907461bc441187411a0659dca4e85331105340e1d18d030396501c4424d5392d6162c2c8866101f255c46a98d510a9222dc6ab4d5991e622840f088c29aaf34e47d14d538032)) (q (ReplayFast.packedGroup 6 0x32d23f8c3a309ee2bfc58095ed29f10bde6b982c705ee1be49f187f08fe70abc33c42f7a41e0bda3d7c4ab0a5714e4a4b446f807e0fa2143c2870632086a179cb1710150b9e9ee84ea858f359c0ea8d730dba1b6c16382e72bd21bdc17980031aba34ec3f98cb31ac608c423742f380225494179446f95b610642098d5f08423582173c00306ee0e0417342c79ace0754001837707020b1c173c7af05cd0b1e0088d7303aa359c42183770dba14ac36d851f105e019416386f70cee214c237884710ce1664300885c90cf147c1bb80650bf6217699781aa905f35cc163882f10a716cc424c03f264920be6b986f7266221242ef882e909300446b981d510860df41bb86f70cee147c295846f0cea4cc442386db00060e0c14092d10df21b741c085990c02212418a831900ce3a7435486c1055213dc0778795137e2ccc595834527c1212600886db0dba19dc28f852b08de211c2cc86012af620ba3b4c32d0ed120be33a867705a620ba423c8f511f223f42468d6290871b6c15f95e90fe520d601d86c88fe7000c6ae8d3b058a35b2163c5250a3e5b5a161c003058634f46a182c719dd0b0e16182c5059233d23e9c5af07c11e560018d3b19b209bc6b442d385a635822dec5df048a55ea1f0c6770c710c4618a939283ab000c3ca81d50b4634ea0eac7d31ae616f40ea83e106221e54b3c8d470fe61fb49738053000652dc69d47f38b965b4c2fb47d399661e541888d7303aa16f41f087d30006351c6b18d3b1ad6339c68885a304520a3c02c82088fa70df42928d7b000603bc6a38d631a7635ac66c85a3045252aca778d5f1ac200fc3e987f1809a34723e9c01100c6037c9bb921b02a64c523cac1d51acd0c460ea8d6703aa35946b18311082e49f46af8d711a9a1a4636d933a87c3359c6b183e10622107420b8cb31aca357c93e92ed25010f866b380031a76351c11485cb1ac61a446b08795260a197c3f483e10cd649546b447958db60bc48f086b31ae11a46292837d26b62c1a2dec1d50b7a14941be8d671ac6359468e869129f60c4420b841d00ea357c659803f0483090465446918a4a0df49ad8f9506220c34b5d45bd83aa16f4b698d668b7b07542de45bf8e761e022dec5bf000614941be8d671ac634ec6b585bd1ac211f43488afd046a32cc9ab8d711a3a5aec359830d182d1a460018d3b0b46088c12092f300aa32ca2dec0031a76074c6b58d670b8a168c6b185bf03b21fcc3ca822304820f8465987eb0e921f4c01581eb1abe16f42dc8d6d1ad219e430889550d211f4e0018d3b07c21fac3a485a3006e4e442298d6903d616dc34b8d6c8f2b14941be91fb1af51736b718d148b7f483c188cd6705ef358c2088d6083ab00446b986dd0db607540ec85df048635e42cc860d03ca4b842cd85b30cea000c6b18d3b1ad635a46af8d6d1ae2074c01b861108a60f142e686810f961e54ad183e3083233cc2df8cb283ab35cc36e838306fa0bdc0ea85dd26b619d492e41d59aca000c93e92dd03aa088c1268d471a7635c468e8d09196600ac3f841d5a4fa177421081e525c2182c2cd80031a8e358c6b48d3b1ad635c46af8d6d03aa17443088453006e0f1434087cb0d2a5ab217bcd73062235846b282f70c1a19d433b87d3105e20d4169cd471ac635a46b582d31abd20d60ca800306ee0df41c0930325da4d44176831f06ad20be0018d3a8fa71f4c415c0031a8e34ec1138cb28fa70e0c1be82a51966344c56a87d315f90bde0088d610dba0e0c36d837d049a0bdc33a85fb0c020a942cc8cb31a26251c47087d38ca235aa17bc24d0446358418882f70fa6344c65947d387060df415280030a5235046648d551bb636e401587508bb7176c32886451789176e5dd8647193d14a64898bad17490c4629285292b0a20ac18884eb1ac20044ac283110bb61b7436d882f106a09343e98cb8906b4e546af840b1ac520be292837d1af520ae36d85db0d811f4e2d98599001e4c923d7c6db0b621a723d5c37d07021aa418b925e8f4b04248e4878f86e206aa37ec37f06ea0b9205dc0110176595a35cc01101824a4a351c6a31e5e383c0b58ef68d473bac6f481691bf51a0e34189ad067226a2341c33f068a2b622cac0110b7646fa2c5c00d25b5160e341960a87831b3c8aa422d866a0f02081d401231a493200fc34b27110046116801f0206004437043cf86424f221e6c4d11fb108b643f80118022162c2ca822d0f1e13dc29f94cd0d461b041e6940d0ab6246c8e389051bb90f36116858b0b2a1e3c00884f70d82160c1e7804d079a26044b586b112be25cc24683f3225d0f361168583009a0044a6686a30f1e13dc1e686b9121225ac34c896512ea12341eb910c8d731ae42ab8103074208b42c1804d0022533425586b1291a4fd440f87c509a60fcc47f46b9845a1e3c00894cd09ee040c445888f19a621d2287c6b127e908b600f822d0206072c4b5888b130e25341e9d52d0fad08b6008891d0a9225acb308103045a25d44b2848f0ac21f548c59489280223a40738613123508b611685492916040a116c0110a9225acb308103079e0f3440f88230e1e1efc116809b0ac21ae421b897b0bde143c24783d31159143e08188a907a71ac41a186d6845b15244b59661045a1582081c3cf07a60044081850f19be24ec49785830b16165436086b10df2) (ReplayFast.packedGroup 6 0x24b64968e9496070ac4ae54afd8a6a55a256ed49d2ba6466242ec85d110d2b6e2a58ad98a6a158a48bd1cf122d26160ec81db076a261245dc389071622ea4a6c5490de123b64a688ed12220cdc41e4ad5ad6e41ca4b6c67120310f8635988ec85a716342c2860b0c12164c0ec81d71a7620ac6b9930d085219d41f082d291b707640eb8d671a7608a46a348c792da236c31288c6959b1bc43338564946316342c2860892db18ac313896c935f3a9c137901a92031a5c4804987a036412c1138e42930b039c151498183ae407a4bdc417272125d68058e33044e40ea4b9c62711a9242e34b890a82cb059472781771be105960b281751e2d25ae0bd816f1ebd058e0ec8017004207740af95b302c50d9e40988170ec21c4caf0836707752596a0091831019257e29e942692b7164c2c29181073218dcb36495581325492451c551025e228a4a9c95312aa3c8420c8f1a92ab103c2098f1c92a737b46f5840b1bdd25364a68327064621024a6c839065a23ba4a4c371062e139418a49478b1a07642cb968a91eb1a5c47a49438d2e22ea49dc697107124d634b889a925f212c4b094c9125124b61378f8492031a544804595876209841548399070a0aec15e80c30b2924962489428924717749a0491f841e48b248ec55f123a28c4514491d892e127451046538552574432943a7826a0ca435b83a7235906d69e981b491f3004c00488f892370ad41a582e891d314e439147398ab6211a1e9cc310e720f4c502947917a630dca0a880b231623a4a008b9291d3304c4748c3d1236072c54883a30e720f4c502947917a630dca0a88150f7e202c3e0918b0a6a30c42a38909003204a461d86f110a611f42b0491b8e720f4c502947917a630dca0a88150f7e23a461e8c310a8e219a1e9cc37182623a461e81cd1862151c1e98866920b04bc0fc473991d230f40648c291862123c39c8a91182623a461e8905016e0734502891f01821a444848b93019230a429988e9187a1524618891391ba5002484c3b501ce06f2482c8e9187a304c6188547018e2d141c580c9185214cc247924691ff14cc0e583a1115318ac1df473991d230f460981cb0e72150461480c7168a18ac4548c308e73503c0648c29168a1ce439dc73b0fad1ce64748c3d0a66152c60981cb0e7123f61eb8537098d23ce8c8924c91d323cc5028c1311d2132c1cb8bd3066e1bdc1aa8697293523a660983a311fa4f445a28c292366202c8c588e911fe307a474c4f511d123fe47e88f30a7e102437b949891fb304c29f88f3140a4f445a288fd25ae30ea47ec345071658d2479c8f3186d23e62ad869101c606fa479cc13074653345e9853f282a202c8c594c311d3523461d48e1a82a47e492048cb889e1de2462c3930c560b92456c01b002a1fca1dfc38d28b20efa454c52f0a7e150461e8c29091e151c1c692068b2b098415191d70b2a09fa39cc565091e30c20c0c1810e720ef2008c55b257e00440e048a3838e0e840bec17d036922868c7924c912f0e8ca8144518d2e0ce4228488f825e48fa13dc02b044e014c8d2820a84f309e413d838480f7013c0bd807a9117104424f928926d12216016841900a64022441c0a50082004243fc1c310fb0dc40d64875a64e4d7c239486f80de1002433c5310ac521761c693fb236e3342429c4ab0a8a1352423c53d0ae51fee0a0814b0175196e2f0878d0cbe498c32d858f0ff5210e30b80a7089500460089194905f0044aa547f3802259723f8c0112d351eae00895508f370044b204795802254ca3bac0112a711c36008954682af00440ab469180224d82329c0112a7504de00881368c5f00448df40bd802202f2316c0110c5d173600886528b3300444914525802218b2061c01101850e06008947e862300447c942f780224d52171c01125450b1e0089294858700442cc40258022009212ac4192b45075690d8587089505b620893130d5503460ea82c71aca0bdc0b680d08413061c3cd416d841238b4104837d07020c540b682550d220b0c6de84171b310b0e16184172dbd0b0e34896e484ab08241be8381062a05b4b61420980060e045e585ef0b9a4bb436d837d04a24d4418a96c325521b0a068c2f7058e17bc0ea800304a208243f881d5058e0bdc068852506fa0e0468c8d1f038609545218823075e155c3a081b502520c4212ac1d5058e0bdc06882090fe214941be8d191a3e070c3d5950f148508263f881d5058e0bdc06885ef00060b0c12a82e3160614d42a485630faa462c68c8cad1a2e347c02985a30f56540cb5186eb06ba082433282e485c7075416382f701a217bc00182c304aa034c3f88d650a4a0df468c8d1f0f56502c69b8a4305c61dd40e042e58a6a152438642c383aa0b1c17b80d11aca17bc00183830db60ddc1c0806304a24cbc1728adb05861a7c2db8281159a03bc3ca47f185ee0b1c2f781d5000609440ea82c705ee0344451852506fa0134aca96bb06ee147c0d581ad020a1ae217bd20f0fe61fc403387f305ee07541638d65241e14941be8381105e5aec14382231086000c6938d171a6634a468285a300be4bca421c2f7108520be90f96d48fe70bdc6b982c7105e17bc90785cd0dee00fc3f988438dba2b72417c2c7241e2f2a3f8c2c70bde075400182592b1a35cc6b286f70cc61be457687f1135e0d1469e8d772492))) (q (q (ReplayFast.packedGroup 6 0x1e3c0ec81ad0356139c0dd824f1a7e20d4077937889cf07640eb91db257e0344077860504a506ee14581630a7e1d7c0ed81d718d226140d680af099630dc1c6832107761e0c27381ab021e4af43c781bb00ee0274077850326f213bc41e41bb801e132c2c283ef02c6261414588310a7e06b405781db03ae31a461b85930c7e156c2b992bd0f1e16340ec801704a603e430286750376140c90d8839109620f40b78f851f463eac7cf8fa10056106496f484b83ae3d3c7a68f3d1ea6104c01592de907333f47208e371c7211f44ab478f8ab614fc4aa92bd2ab2064c3c7483182c6156c29f86f70ae50a6e2c985850536256c31c8973104f1bfc85d429b8b0a165c14d8cdb0df21a7c48590c2853707640eb829b0d871814555429b8a0e1be485541638b0a0a2c434882702c60a6c2cb83e199b61a7c48090c2853721842c680170a7e15cc2ac92090aea0f8414d8585001e0e5c26583ef1cf2140a14dc35505360dc444c43e190c214fc2b985590aea07640eb82510c0a140a0b1c82705160f844aa886102c621849e8853f0b0a003c01085970d3a34fc48091af11da0324418887682c714fc0ec81dd02c6156436189490add1b0e00780210356562c09341638b1a165c3608163128d0f86145882710d216140ec800f0b2e075c41c834f0df21a7c29f890107c206ac0c7819304a6181402693251d0d0f8641c834f12020e641c386f90a7e16342cb834d0d86161434f832129b21d7ca6180c910ee43041f08ce112f920e61908585001e00842cb88610ebe14fc9e8884b072e1a7c48091af019221dc41c887119c2221a41cc1c71072338442a48998b1a165c3608cf490ef22fc2c985850c7e24a485b484b90c24f4419085930b1a16142cb84cb0c7e22643618831122222fc3598929217120c62c685970d860e3441881c710ee56dc44348318b0a164c31f8c131062212c31590b891330d2414dc021001e218429f829a912b0e34b1a487992c218ac46848698dee0a2c41381d903ae21a4129809d0132218429f93fc90c3218449e4869851616342c28607013a16142c9895b0c7242ec463885d819203ea413c28b0b1a165c4348cdb1a7e0d243618faf112a21e4413885d10ed225669f834906420ebc3598917197d21a62c285970d3e24047d6482d8d2e23ba3c4c6b71f5d1d7e1d183af075a21e44c288de8517227c3c4828b03b6075c4c2882d11320e7c634889504ba1cfc68d8781232646cc45384cb01920e5c496875f113520b60ed81d7071631a444a478990d21e2445a8535113e0a2c0eb83a1105a22541df88ff125a0324453482d85160efc30e8cde8f13227c4348789105a0e841458345239e22ba3c4c28b0b0a165ca66869f126a3eb2145c1db03ae0a2c44f878910d2071c29f882d299a31a444d88bb0672530cb1a88b28f130a2c44f855b0b0a165c3c4839711361a7c49a83391aa241c23c4c28b113e3d1c0578789112a0e2c4c284cb1132229c12e8c308f134f44145ccfb03b6075c14580d3113e26146348899112a22ac365c25d073e2352145c89f116a16340ec8597039a0e8c4168985071a184c2578899113a1b2c45986bb27d63b446b7904d104a0a2c3c447b58f6a354c83182271d11354e11a82291c61262e0f082d091ab5004328919a912323540e688310c56212a430c98b10c222426a8d62306a5259e45f89298c5624a246ac96711a9218649e9647038e21824b3c62b12cd353e1cb84ca91e723cc91540b184ba0a52051c0a30162454c20d8e8099f7227c43481cb1169262eb23968e927b21e4b23893c92e725cc4c54c3791be22fc494825d072630c631592cb2365216642c858d03b2165c0ee86c1186e58d241ec73310aa30c441e85390d2a33ea6a6d4f91a93202c8c5948e9a8f4fe4840497d926258d44be4cdb872e336a6a1c33928a1350629a83be9a7f0e5cac54d3d83b2075c4ba4d3b8746468c8f14d3989ea4b5a0fac1f50f5534de12b803d04a134ce2f2829f0cb134b60b385029a530aeca5e4d2788a6568c33393809a3f13247624d198826539268bc0ff0e95145e29d843f0a2d28560048400900714d434b880323e121f619f869727b233ca2cac1bf037a146443e42c78762285413082a3042e0b1c2ca4cef99de2f9a687c04b08e51a2e27b81910d161b02163c3b104c20a8c90686db0dba343c163863323c90b7616e90109a2b0ce44a048c391863a8a689d42f288509e600182789a231524a4543e3806a0f8a655c41719553426193950a83e7180c0f948ad801a22b2355c4110d55341e2ab96a4826f0dec09b484388ce210a682c0031a7d0b061c782c09a070ca49fb428b851e0a2a149c3a505250b5e09182d6905f0e5c4174cf583b2589212dc1cb04b533ce1c7960e83e70d3c0f94383869e557a09bc383026d33be9e4877e99d751ec3ea49419282158a450c8a10fa9339e065956299bf0e64b364cdb869e562a634c39918d12eb65d68be699b313ec9524cc98b5a221265fc349069e24449d388409973192485f498183b226048278229216532d61979634995f0c8c1589612995b0ec418f4ca98c8a12448f64c3786420c5a618c345065e20f20b6c47f02d9247e1a4891e983f156c0e04c138d6620f25e5c1c72a812eb63bf918f23162b725d2d45f29f12e4e29a8b45839625e61c6833912f247c2583d1f9200d) (ReplayFast.packedGroup 6 0x13fc21388c7196d13c628584c904120f1c46a84ff1b4213c466088c7918e22ba46ac50b0a62153c1e388bf118e158c1e283cb078e1f543eb87c10f721354468c16b097d231e29883c507960f1c0b7817510f2214a45fc8bf1b4210b465d48bf883e108c660450b8a62142a278c0692d0213c245dc2090a0122be10483c5078e34ac69288af1a4122d60878cf0915f107c27f4841860e219a417c209108224fa183c7d70f7220ba102c205060d226628583691131227e1e583c90a9e1de23d2c3cb078e1e92448c33f0da9142e1e583c70792153c2854883878a0f2c29c84be905f0f141e5882e841308244414855a3321204a4e484b87960f1c448483bacc6130a104c84b1082215410483450672213445a883a90ab21041d1889f113214fc42588552986005c4b142099082215c4578841071a14fc4258855078a0f1c1d1889b12ba25fc2ac856f099633c41b883970d42240c34b88bb038e22240e08e2d0412440245dc10f03023f447f49303083a3fda45ad21510ad22be42a88ae802f033c00b44eb89d6179c17748b387d20f9c0049364913b0f141e594150d3649da425c84b113a4af2425c89d108222240cf853f0ade226c42547a58f4a4eaa457c841129522761d1889d09ee210442b834527a2233c453c38d114d2276420889c9157202c8d948a7a39a46ca3c4c2f10f11227e27b889d913625fa446ca1507d11fde1c684910fed21de27a92c490ab2154441884112e1215642a855b116221dc27a92bc90ef220c44d88e712de25fa42ac88310aa0e8c43b84f51132223244dc3a311311e26362878891330f2c1e386b1291a153cae248779106215495e884111111c8e3918876912b12443d648918f4a1f0c26a4887a36618ac40987a708c1220e1e283cb12664f44460853907261a5493b93fa90f31f0c3dc84be8f3715440cf83cb079223a43cd4877903a5232438c38d17cd1e6e3e1879a90d30d148e744c5878a0f2c1e485390d2a1312430c7792b712156418885510b314fc69c4855833e25fc2ab87fc9097150c2ac87fd12fd21061e283cb0d2a14e493b94f88473078411c483d871a55a43678be68a171c8c28547fd8a721ff2418c55107960f1c358883109a520e633e843101f120c63e2881f210120be34a853909791ff61e283cb07921a543e4d3ef0f911e6e1e583c7025e1352285c7c30f35130e261850b098d09ee17f827a8ff70ad41a4956128c600923f8c2b528ce0bb41a493b2850309841b982bb0502475c02180248fbb4b3c34147a587920f2c391479b8d62134a352c3990d491e1e19783330652279a3bac06f0ff91d962c292ab01591d7e08c85848e4b156c0abc15703811c361c583ba8d7314d49ff94128d230afc34b86a11f811a263d2852c8457391c115904e8c5b1e1c3df877f23160e8c2a48535159a35022e6c0e7054d166620e80828b2f16dc30b8162801f003c4414593801e23e22c6c00f0ff5004600780108b0b003c35c40bb801e02ea292c00f105d13be00787f089cf003c3cd43eb801e1a22188c00f0ee90bde007870c82af003c0ab42d3801e1a42161c00f0c5907f600785cc83cb003c2cc41dd801e1492061c00f018502f600780bc83b7003c18841d9801e0bda0ebc00f0fb9058e00782c2804b003c012402184f207f200ec05d2611005e29e856f0a4603243b2895e801f003c1f584e70042088c0ee858d03ca075c0ed835b23120b4c00b88390b0a182c2048a310cea3e144188fa31f523eac21784291f3e13bc7d04017801e139c01082230b1a161430585ef06421d7c29f8d3902c60e34a60897c801f139c0ee802104460d6c1cb802111b6139c0ee8223107a0d6c39281db002e003c0eb81d9288e028419085930b0a0074634853f0f2a34e426581ad076218fc0578597186e225443c483d8042088c0eb81d903ba236c273835b24c220e639281dd001e076c00b801d10c20ecc3ca472589ce0774010822306b1165e01081d903ae42b480b8229208d139e01081dd09ce0d0c1a3884089cf00841118d3d03b2075c234858d0b0a182c214842f08120fac30486750cee402c836906920de419427384ef88fa349a0eec02109de0d0c0ec802103ae077423482230b1a16143928d3c89df076401081d703ba11a4111858d0b0a165c305809b0d3a261c34a893083bb13bc2c2859703ba075c1cb81212b1113be010858503b2165c0eb84ef0d3e24044c34831804207640eb8f851f32089c706482d834e06a41b8878f8a320702277c02104460d4c0c4818f07d616340ec859703ba1be429f81ab06e20c7ca6186c089cf00840ec81d7201e40fc112906687d700840ec81d72b422604111858d0b0a182c21890aa87c300cc68b428b8a6a151c2498864804300842af86f90b0a165c145802107c2157c0ed81d718d2164c2c2829b09ce0fac1cb84cb0c7e42ec448896687d716142cb869f07d6430a273c55f0df10fae49d81cd10590a6e2af955c83770eb48ce416399ba24da010c28b05360a2c0b188310f1e156c29f85930b1a16140ec800f03b6165c0eb8c69130a4af42b981bb06e20e1c1cb92c103821a7c3308021049e094c07d83550cee181496e80af0192068c3998c3707d6216441c84e702ea3ea47d6892f0c56250a273c5850b2e1a7c78a895311e9008629f800f004203bc8d741bb8516058c418853f03ae)) (q (ReplayFast.packedGroup 6 0x500246bc27f050616bc9e748d5864e2c0a469c70b0af5234600a8009024d233e1468a7c919b086465648c98d321b62463c345067227c23cac33702261e52460c10f195d22fe2988533191922f615d831e800f04ec96c800691771acc60748b987625292457c6b31875227e3598ae8913b15244a7489ba872144a44cc58126cd224e19791a327d1222629c853b1919221e405918b2802315a22ec3d708b91f2e34b869517f503361cc80cc8e0f1c1c3e548838a6a1cec2b248818d662d0243dc3930c590fee35983fa90e70e4c2a4862c90db18943138b6090c7154c8ea485b8db648ba42bc10d00491d3ea008c9e816b02d43a74007816a001a380c0b50e011f2e05a87ca8af702d42bd4707816a1c1a374c6b318591956069812926f1194ea008b688c3717c436b450d8a721a6c37442c1872e20ba075d1930a26499c28682c081d309841cc83b50caa186caba81fd0552194c07580e92376147c29248538a8e28b2401c33f100521461c8969c909b2da458781e117ed212e1969526908314047d2483b93c2040c51648378d662a32419c32b1a7520c634b8d4288a3340c9f3850908a120be29f8f4703560104416c3b30e4a029495f4829891e2382140c2c305011ff6328848f280d1f26a0087c3891e23723dbd3fb23be504a3d2c3a3230a51b23cdc34512811d8e1d1838b230a5002262c535098918b69fd91f910cd142e24b86452ced13fe3ea8ad8898b46cc8fc890e85fb0ebc0cf918f23160bf439844ad856a0d24aaa43cb871a4f9c8c195ea879318b4ad443c5871257aa1b4c045255d0bb667880c90a82033c08c82ec860f048415b94790b0a05340438198841309740dd40b5816a1e6c285830704120da41e2942d10650f161048cf106d221342a49477091e21421b4ccf10a6a15241e583c906d20f140cf84ff0ef2202c256838707321b9c460862b125512b61b483c50a6a0f241e58549033e1de43ea8561101633c40d380c7095a1ff44ae44ada366123c46643c599e214d41e281a7015e031c44c43c5872e21cc425888886d3052425684af105a0de41b887c284131524087820900921e944258883098a1edc1b4819f23161bc41e2812102321d8c43943c59052006441b865110a1082608787a504120f1426286f91b351e96499885709fe047c08c88890ec721e425743078a6a1d8c28587c910960c1c0e6887b11e215741cb852b099624ac41781ad034e147409287a4905f14d405780c7110e2302183c7c90a6a152418347c98c3e24ca285c7c90a92142c4b1882f0a6a24e40e6885b28f250bc057888711a520be2a4884112fd0c1e18385628a1714d4417885b099624e41cb81cd0a16241a417d2150f93241c425897e8f7b052425684af06f20dc43de882d0f8706ac060851b021a21e23dec11f023221e23d2c8790b2a070c0f2837b01591e6e104882f13051e561c4869910760ef23c5c54716151d8e1e583c9033e152c0e48ec68e57585c8d9452b8962054c08e872a89ff152c29a879a897f0e34af543c78282052c2c240b5816a1f2441883c70a5e1424286853523621e921e3c7c30232047c08783c507960f243ca84bf0f6e1ef43e087a7078e02bc063852b110213fc436452b818e02bc104878b10c61d8c4b443c7824208241e3884b12190f1e0908119023e043c1e38853025214ac2cac8790b291e5610489831112224448c86bb0f291f0e10483cb078e1f0c4c1888912ba15143c581a7105a0e6409488cf09aa47dc8d947c384121f0c4b4889311361d8c49f489b84120f141e59479034e24341cc869b11ae12f493a94a08ec708241e283c9015e030405b80c705a6235c484862b11d611843b182ce8f8715141e583c70f1651e40d3839911361f0c26a8129105a212c439489b878a0f2c3dc9193097a1a6c47d91b311791e2e2a280af018202dc063889905a624243c588c911ca25643ca825d0ca21aec0dd962112291e2e1e28887117223343c593f32801221e1e283c9110d22661e283c910da221c4404863878a0f2446084ff12551e9610489830f4a24323e4c0b50412150406491b119e2033c08c82ed10c6224c3e48983121a067c3d24863821e218c29542ed835a0dc443c81bd10fe051417682d290f3038c43c48918c2609dc43cc0df004914ae1e588890a5621ca431c545033e14d43cd89330f4a23c2425c53911391f26104854d12ed1e961e283cb079214e434d87c8816b02d410488630a6a226213bc0e304ed1e6e1e583c9033e072c76347958a8a0f2c1e3963b0f4a1f141b494ca816b02d444d89328e0714d458391f08a170e2419b83cb079225041b48ec689ff18ac23044f18d622242176c5230ec902d6104879b09e2224c27f82090a1625a429c80b50a32147c176889d12190bb63f283c507960e5cb2f9665255e1c0c3db84bf021e0bb40d3837906fe02dcaca87948e07153c26483cb078e1f0444f84d5115e05bc45f40b58a7208241e283cb0792503c46b862b016a24341cb94f1035a043c05784bf0e061182285c20909960e5c47b890c89ff132428584ff10f214e42a783c50796227c42587b7097e05a47e44879899222ea27fc209078a0f1c6c68d87196e109c27f450b8a72153c264850b115e0f141e583c702de05d443c84d48a17153c1e283cb113e212c3db88d089e3132410483c5078e142c2788d8d1b0e) (q (ReplayFast.packedGroup 6 0x272424782ab0a960f0c2998281070a0f2c4fe4819875e152c15585652a021f543eb87df23261c4c336919f107a220a336c3af0a9615943ef87130fae464ca80883d12a918fe3158a608c6719ec33e85af0c7d0f0e54183c3039a2aaa1e1ca8310720f0c15581cd0a6618cc2478819151118ce2a483a30a662b6c0e6866d0c652b6e3eb91930732031c8eb861d0a252a0e1e1883910b6514c541483995b6073441c8aaa95b720e442dc5330a92158c46f8560850b0ec41cc8261018e475c142885b058607f4a9748398c3e0aac1e18838942b09a415248398fae464c29988392366294a496c0e101ca009241cc3b104c21a946348279056a24b21e1c5330a9607242b18839142a07242a587d5231e493c1e987d7232614cc3838a150392152c3ea918f249e20e41e985330786302a566c20f26da4f1a50ac1c90a962854155855f03922b3256cc3d728a90a061d8839904c20b1cabc8c6901c2000c1404acd8a0e1f524a3c217054d0b56a8482d518d1141e8c5950f0d524664321918f2bb604a4a4e80d315ba0ec49e48217041e5804490835b06ea0bdc4a38585035e146c28c890d09e6141c21380f4907314cc2af86f9075e07242af8f431fea48d406985070c8620e2555c54914292a3601c80a094631a0c19d86a6942b14cc2b14987a7b247c23d1c80b2316500451044b78c4a067c24e85490a6610fc8cb881d0f46464c25b4985aae606e246ec48f1339081619882048dd7152446e86ea930712642478a16930315243168aae8c67227452841f78c6607da4bdc09101f524ee8d989d085c3151c170490f8c8a29a2324c4910c9102b617180ac8ffb0eb43fe45bb844e3322010c5bb00410b86299890e816b00d4995405d80ba02d20b2c16512750b5617082d48e4b0ecc392491f8716461a3c4c4c90f11090603382408b530ec448f43e38b520f8a32dc40d0cb50d9e1c58366906b16844bd41b5874206d20c1c183106902d62ea80b4920b0724482474b80661d2a4bfc41325bd13fe2058cf889cf034c0dd43db873e0e8453342ab8556139c1ed84ff039a072c4cd44ff87b6139c15584ff175e2884556839f1143152c45044ff87b6139c155854712fe13fc1d08547114314d445044ff8a8e276c27f924c92ff266c5338535073e2282497c535125d24deb3e8562925f0e344a043db8556139c1ed848f0dc21e6e0e681cb133919b61c5879a89cf0aac273866d039a1ccc4fd852b0d7227aa489c32d185122861c6879a89cf0aac1ed848f0cda073448989dc85570f6c27382ab1896124c61f42ab89320aaa273c3db09ce237c1ed87331142123c604852b0d722f5a450cc0b0d7224ba273c3db126e14d42738b97152a312c4508ada89cf123c54b8b9915b60eac7a181f90fae034c0949193297e46cc5ec8b4b072e031c07a8c550126022c34a84e724ca098ca01493787b614d44bf8b971896151c49b497f891e25fa46fc8df03922a542478a9692ff1ccc1c24497892e314c2478c5a892f125c24e8c4a91bf28242478a0a8e0f189428944b7a8aa12dc93243db91be0a6a1ecc3db07b21c1a4bec103144125c61cf897092ef46cc59d41b7875606da4b9c32d0e55220e50488831385244e1cf8533122525c63158d4092d30e2caf5492f8a562f62336c55f0df214ac49746498c9218a43364967865e504c8c1895c92c707940e049138a561ccc2ae896301a6070c0df837102a605642c2837b034e244c0f24965871a25924b1c9630ffa27f419189ec92c71cac3fe89fd13da28ac4e4869b05620e6406394a7287d25761c5880c91bf237c0e581cd12ba25864c8899d0a8e266c39b899e92bb237c0e6855f0e6614ac3c383550df2256e35090f712b31a5c34a89ee91b727743df88da8e570e343954957a9f247e446d4913807603ca480c0c301ed14ae2ae852b1202030405b887903ca06fa480c55d0a56241c2ca81e510f20dea46fc9010e66237c0e48a9714ca2a542a385331225237e50489d71416237c4cb4907872e04940d349019202302429a889c9203152429988dd0a92240448349558d6627da4a9d413138123ee3238c5a870b2064605437b83860dec47d887e8503098414042bda2ce4582115c22b20e508a680890410452425a140c217070a0af410c8280929f1a5453d494b8a324bda4a4c5810afa59ba35ec6bd02c5251e0aa8d289263095c498824e9287094cb5f9212927f404c8218229214524f682790b30452407a49dcefb1c2924e62be9028850b0a142dd827e815b009406180ac836f03640db49378ac62c5c3ea4935981a30241eb8c0692670e8c4a044eb8292157427592d4926316d4303492f8e6624661aa87871f8519968a9866522ad13fe8c784fe836f152c0db427b8baa16b413d49178c3202ac225478792321e1c48b492da3e229ca495c6a1122a45a248cc787123124a60ae8155004924661a2833913c9245e4fb833f1791245634b869517b524461998ae2921b146c9c3490b856a0c7a16ac00305a9241e37888f50ca2504c5c24185830a32ac67b90f892070e8c480c3ad2d3107560ea852c91f7147405648f9803612c49ea48f5a826302a478c14f003d23a60a688e891df0decaca82e291db1a6c55748eb89324902474c1430049239e1fe843491cb0bcca0a48df875603643fe48db8a8e123c92048298a8e20a239bc48f0e6e) (ReplayFast.packedGroup 6 0xe141558a270a760c0c5088a03073a09b41c6885f0df255fc359883120e6200ca2883bb2c6a0d64349868f0efe28e411181ed2316006480f86ed13c6079c327864d11a50c0e513853b05560e143998a3914220e8c1c69635291a20c4190953f103a27cc8c982b5060655a21c2c2ab146a28444d183a1144e14ec508838519d10aae51389cf08c218ac508838d0a760f3c4f180190dce202c8c585cd05550f3e31583cf14211c8e10182a6892f097c15280d306fe55cc6834461944e273c315853b14220e3437388170e26268c1d083bb08c2278caa289a30c5614ec508838d0dce202c8c5950f0d523514321832129ae54fa230c62b079f14ec1c686e711ea202a1e5c0af08c10efe2ae8962870b2844aa2953f1062084c4f940b38d622782003c3bf27a20efc00380b327c6266c2ab8a0907460f2c4fd8a2329f2473c1e7880a816702cc4e193e3132e155c1d791b3101614fc8c7918b293a2b74a4693e701a6283c4fb80f701f234e41078217151902ce059853b27c6263c2ab83a312f20f2c4df89c1095a272c4d382fd8686473a059c53b016509ce1cb94f1023a16140d640d589561c8a003c0071412271c4ed87631441001e1df80070a7603544eb89bd071a18ac1d186e71016205c8c58713291a57ac24b80d78e66275206ac0d513860e344e180d7139a1ccc295838513821e1c4df810182721dfa06bcce50f1226fc16089c081ab237c8d9880b2316500450540078a76001c4eb89bd01670e8c4544007800e270ca8894f91395001e1c9862b04ba237c41f8997033e0eac8d9880b1026463c8c582fd0e621d84aed949d291a09cc08080d701aa02cc00346fd83c226b21e8c52b0df90efe51383bf142222744838261071a247407383d10c8628bc1d18553115a47549e3953e923b28444d183a1050a22b2483c89d1422273c1c591b31016205c38995eb140617344d183cf10e123beaab9488913b28444f1839f11de273c29d88ad142250b444e810f19c627ca47ad18b280228ba477ca1113c6237e1cf8840915b2844abf91cf146922765088213146a54fc8e748418a7622a241cc99d105e27f2353d21b05de592a2f1c5e3241e0a9a341c683067a1a9a40cc9fd065e282a401c78706aa41ca3f9c647217d1c0e8678ead08aa43a2324c69513950efe38183bf142228249e889c32366202c409918b0ff24f444e18819132e4f8c4eb864914150efe38183bf144e4f444e3891f14410efe1d1853b0c4a0efa381ca29142628f41d1853b27a222a44e8450ba7922672155c49727d60aac501449794724f8c4f042aba7c62752074c54901d2120c14082ab039a07246278535152a125c60493eb02621aec40f87c52382313224bcc530a92313424b88f70ac22f5c3ea8525231632f45cb42ab8a6a120c07482810abe0aac80387d523164fac37d850b07a60f24604450b8906401c3ea918b0fae464c2858cbd0502157c18983c916922e5c42084830e062f5a285c6e118a50aae64a8c4f0a16321a074c5350c3e200c07481c90a92120c1408a95189a506c37e8c0916920aac8ef8838855717343f940e99006120c1408c4f200e0aac3ea87d72316464c44e88392b062d240748b96913b52341ae89809007120c44e880317ad22761408c4e8fe72e5ca008c4a84cf099c01241af85ee06ba1bdc3972bbe22b43f9858510f206b428c837a8eef04c490846fd8732031c28f8907034e503c08e851910f2237a227c44f0eed06de24781b68a4b039c45882771212146429181510eca149228fc0c70732564c8bf81a704ee147c08e82e32a35084e063834903da472c37e826305ee022410994688907120c14081cd0a0d225e3588896908346f42808dca8b23123c2c845cd81ce219a25bc20f0b99120e14088410392227425b848291bf06fc42dd4f501e112de2a4855f11be23bc07388670a66216c247878b096d216e47a91df10b523be4778905973256f442d48ef91ba1e2c59048038d62200a433c3b3038606f428c886691bf0e64063940f0df2069c28085190a3e24acac9811d0b2a21e447780f12a3653d2241c2811082072444e81c90d622a5c46f84831531227654d8533120a039c458890918ae1464433848f113a303a482c549173a315c46ec5330f912316a7a80f89107123c35d848290cf09dc0a88585235e03c401d81a890b746cc5a548418502141a41ec03b01f5141e2af884085570ebc48242818a0e0a0450486e10502141c50482ab039600644cd45078c3e0a0415585070392006454a483987264fec6264507855600641408a950502141c9d38c088a0f0aac2a582810abe141c3ea886718991e6e1c987b683e307c412c4707922e285422544bf867e0e3c4c542818502157445882aa896f227459d449d8f161e6a1e1c09d01f50a061e182810556152424e898f11ba51da24ec9970a9214cc25b89a5093a507c38344b78a662374142889d13290a0625f828103960f0c5098a0d096e282a40cd197141512fe14081cb078612fc4e191b3102a1efc42d466d81ca251a25fc28103960f0c15582850d4a27dc30e941d14190e1625f89c085030a041e1891d0709159619093c913810e162b283c305020e143ea918b2a1e1f7c38982ab0abe141c4a98d2f12a915961e18281070a1f5429982ab233e19b21c2c54b0a6624742b24281918a0f0c2998819091e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x228646e89d30092298c0e48b7b0742228246ec04911b90336532854b019923766a7828111ba03a44f0899113b6072c1d088db8a6627fa0ffc53503fd03365cd96390c590126066804911b60aac5bd48dd93ae120c5cb48db809203345bd88db13ad0efe362916a8093246406680490a920bb45eb88dd17b1012648c80cd13ce03a48c08919019a279c074804917ba560c40e919309960e1c9fd8bda8093246406689e701d22f64a00881d23264b4429a86e70c3a132c67896b90c820dc402483be8af71d642bd497188d24c04822496784a234dcb1449198556246247dc65111f50816606820515e522ee35888ba92b725dc6044919819a236c6a78a0907a2270c3c58a0a91b7353c07447fd86663aca30fd3eb13ed079e605873318ad03360f380cd0ffa2df4299861f0a921ef45c08b7f0f871f0c68847fd85da187e06681e70c3e274a247c32f142903360f380cd0ffa0bb43de865111b602b459a8b2f0d6214cc24748db873e09744b384e7179a0b3c5e747fd85da2fac3de839f17ee0b3c0568b30819b079c06680e90ffa27aa066c39f0abe1be4678810f019a1b840e689f10af227ba066c7330f0e0d5448c81cd12b502b6a16940f019a046428e80ac8ffb27b43fe940101a620748c991b3116e26fa31ac0cb0c6a59a467341e783ce0aac6a7828101d227844ed89df1a22236c41148af96d225c46434819868a2062375c6c50c9e3eba247c48f0dd5079e15581e688c30ecc15a86130696051ca7e827708c1193e35888ae83cf288432780e90502157c37c851f0d8a14040f3916a94434604327cd4f01d20a04429864f103a464cb1e48538a8a214a155d1b128f2030405b82aa942b1adcb1f49ffa00e57dc3ea49d18d764fac3e394de9393032c31a8d0f19cd26de0678cf1099604641b99495136d224606480f68dab065c08c811f1121135e34b86d50ffe20043e0919309ad271e06494d884e30e3ca54827090af023c0c788568773071c1dc49bd828257ea4dbc025017f038405f41578766055a4dac539016509c6964827093630dcc55149a79ca63ef40ba8f18931701ac91394ea930b5a4c73b48ad94be22b453f400b801652124c0c093011600923bbcbfd21ed0c563bb87c702790a1e143831492f3021c27c88e692c7026c27e470582960504061429390421d9c40f877305250c4604c95ee85570b4c28d8519038206fc1bc80e310f20c440864297875e097432880d90e0a0aac14b4955818a03ea3bbc54f0eed254e0cb80992b9d223e1d786b1111d24860708920928f1b3480e492b81a60aca48ed5c3017504061c7810112b920fe1d7918f23165274aed80d30252097cab2883e82072e7c54e810318b1241e483817b02e2381a483ce5502de3d8a47ad26b203123c604c91aa91bf154c10448d38c8e2ef21afc35f23a1212e1ce81c7109522b60f08a4c9153026c079489d8d5223c203ec40900f9113e19c844e912b02ec0794861868a228a42fc32d0dd920fe1d88acc90734c7418f4263811a098c08d480381365532275c4eb095d1e8e35893f72b0516560f08aea88c3037c04c811b032d06961a5846081d70e3419180eb0349139e8d486130a86139a056c0c710f216540a280ac8f1309846898399019a031c0d393df023224b23bcc11f03510e06063838101f51cc625593f102791bb61d1961a8d27034c1e7468f866a3382324ca4d06562a3a24bc1a7021e513a246c0870049118615a95dc82471c4c19c870c8237046c091802488bf046c012444f86862b820f3c6b1089d02ce2558860800f001c05981e688bb483c27942fb8c863512167c7db291902ce50493d113860e4c31582fb141e0b3c4cb93e313ae0eb405942fb8a7614fc69c8a0d140e1a549fd83d71022204c3dd87a708c10b3e1d78a09141e02ce9e889c30726523440e91930c91001e0f380070166288c9f189db0f4653e2059c0b313350ace12e82b28167288c2ab93d1138e0e2c1d08a2129f22e94405881713f6463c8c5871328025224378865513b61aa432189b10762083c24b400783ce4f440f3800701660b3a179c2f32365035e315845d236502ce9f181b105f6117c4de85532366202c8c5948927d2035c059445f83624f8c17d9401103a464c1c6864885f727744e483a30a761cac418832f13da0e5c41c42cf8a7e0b3c1c686491016204440988170f761e9c389868f0ab234e402680d108be27244e5869507ae0beca6384c288bf14ec1c683a30c561954376845f133e1a4c4ce445f8a7e462c29d819f0aae4664a2e86430e6210fc246877908be515425480af07ae14b47a380f7136a27fc1b880e1041e1c1a398ca2b13fa26cc34a83d70762083c26182a5021e4daa376c9dd13be1a4e2468ad88d1f462c8c7838d074652344d089e10aae543c8cc945d0d52190c50083b10caa26dc107825f054a034c1bf89848cab0d0c1dd444f8d662802167c38d0c92202c409918b0ec250044e4862b059e113c057924b13d9192629d91b30c921b920ddc25d0aae06ea327d40115725222326d5912365118626184bd021e14541e5924488bb5464409444f8a760c161cf8830852b0cbc8d088250e2620843b3881f0ee61acc406836106be0a5432a8304879f10fc3228894870b067c2a884ab089d0c0e34a91c285f714dc21f848d08b906ee32880d903750aae17d8d0683cf) (ReplayFast.packedGroup 6 0x4dcc24680f28e6f0ac4194944c8cab463c8c588548b2329dc1708a7882470e8c8f181231049149619a8cfe8627152c68a430585620c8c95840cd819a2d32051c2ed0a9207cc18280a30a6a2e6c62687c918a9028e18281f30f7a152417683130a4a028c39b8c568147028c0244525860a0c4c0f98049075a57b4a0a431383e6012417687bd06262eec4148bb2862707cc189859117310c4e0f982ed172d0c160f980490f7a0bb418985250a6a0c12292c549177e2ee45d8966b0f850c4e189839f0a6207cc4188048893b1944273431383e601243de854905da143c5dd8957176507ce458890901ce14642918145027e16143b287790049028e5d988e5190d007e00f85310a66028c6a780e91445028ea86801f83e6028c00f8d4f01d20c4c4cb898f093a266a189c2bf03e61ee46a78281116224240738519072e149417ec8c503550316062809301e50b566248c410fc2301a0f9c2ab03e508164ab8a5883e707cc0ff921501460e4c1028a870f6e2aba102c0a30f1628a20f9c1ff0146294c1c68a5081b30e2c32a40cd8f163152051c01f1a9e072c0e480a31386282450682810726298434a8d468147007c6a781cb0a960afc0ff83af0146033406c86b10dde207440f882323261dcc3a0895b2c6e0b5409a80d32ae20812051c01f014607fc6a781cb0a96157c0f982fd06420c4c5a68c4d181a1f6c9f3431383fe007c6a781cb0a960c4c3cd8c090f16302a189d41916750bf6a3c80b7018207fc090839728760de43d580e5010e214c0cb40a383fe157c37c801f0362353c0e5863d014622ec36282fd217231843138b4c85fb18f41d7854b11761b1437790b9103a464c4ad82d510da319216cc0bf14c6039405d949100490b5609a89d0803f0afc00f80d90a8a14d42b187d52316560c066421187520f3a070c34f056a083cac39495012a0094070877c803f007c16a85070abe084429a81ff05fa07cc16c8549126d0bf62af86ff1f61084600f82d510e5007e28381ff003e46c4297854b0abe07cc10883a110f6227417e90070fae1f7c8c987130e7e0c4a17ecc3305fa2ba244ec3a10a0e46c4297854b150621ec28391b10a5e158c3eb87df23261c4c4b488a090f7141c15b8321125d084628381ff236214bc0908cf10a96084443d85630faa1f5c8c7919311b921ee4bb85068423152c28391b10a5e158c3eb9193024233c444e91b310f507cea3c80c1024233c41a78099056e067427e860503e608441f78acb2ae12376a8b895a914353e45b64313a9f22cfa0ffc34b11b9007e00f83130a6a07fc4504313960e007e2a585070a6a158c3ea87d7231e462c8c983af2a06576c3548129003e0c4c9f383d28fcf0e2c3f34b0783fe22762838535075e5a2444e9502914322845a74b03a1a213448734acb89f24d0421b4853aa520dd4429421f9212051409f879901ce0ed40478099043d214ea948acb01e10b561558506816b0f8c90180b4845f412c721822f216109861d8826105a913161408853144a27342628a2c95c71b1c2824adb8762085c48548e78432242a439ca5310e62a6232bc98111cd15a62b4865695b3485c9a04acd882644ca293c51b0a4d2a8e7239615216507c604881f08a0f141c55142679e0205e470f421f84ce087a565c37f2b75084610885fd04ad2a8e6a7828101d21b8450747b981b201243dc8aa295570bdc0d347b99556353c29a8ab9039628241b1ca0d21021a541b1881d0f72208a55cc9971a9a267a555c1cd0392353c2418a9495470364283c4c90a0d2a0e09a81f894d3181421c4a5194a21edc52d4a6381f203dc04380ba856f0adc0909479016e03042c288e9010e065a514ca5915121e6c55b48af811e12321d5c00f033506de32886471579036606c8d4f12a601245148a6314d20eac0e58533036e50bc45743aba85e51e41d58a5c94d314cc24189a1039606dc5164a639a9e03645148a61285e2d3c3c58c5692ef50bc4bb8b4e94c3120c5074a2981b2353c0248ab1189e152c0e5838d0c5a32323ecc0e914490eae05780d681b328a406c89531a9e0a0409081cb0756152c15b838d0a6a51e42c28941010e0534190819681b328a42a58d4f0092036414083970242069c43d80c7072e0a0409081a70a6a0adc183858509f2021c0a6804d032e1264190834f28ee15845658b4d0fb217d434a93d690f70e5c1408121034e14d415b8c4d0d2a0c1ca17858509f22d24043814d187e5a440cb881106420d3c38786d90bea2bba06ccd4f12a628a429a8281285e0eac2a58f4301b221ea514ca291a9e254c024853505020e5c09081a714c2031c1cb8121034e0e7c15b8585010e05340cb83210e5633a452d4a61872e04840d382b7155e53e4a178585102e295c043814d0e26065c190895c945301246a78953152a152454c8737152d0a5e0cf9401103a208441187670e820a5a513c0a5004921ee62a887b1695288694680fa942b03dca1080fa81470adc0909479060e030405b858509f20fa44748087009a065c1a7860d0145274e0748a0e92ef0e4c3168c5c92a703340248a6312a6072c5bd4953819a1b845bd4919813603ea46ec2b5072e0484a3c83c7878e254a450cceb200d03364508049019a23740e5921514d6299c4ab8a6891bb0e5c265942f172e2c843c58b98819b1b8402488a1285e03323dcc7b90709)) (q (ReplayFast.packedGroup 6 0xafc2af86a10a02124a00fc2cb000a0d8c283828101d2007c26389ea803f00141b1850701d20b9400f83c913e9007e172800501d208b41c28363003e152c1c4814307fa0d941e4893b0932202a1fed553079228121b2c389003e152c07480052c12467c3bf87d517ce544c19a89ba85cb0014074822d070a0d8c283801f05020ff44f89553071a27941728365115626fa1fec00501d208b41c2836309aa131400f8005050203a414286a5140218741fe44d586c633921b2d3c906420d92172c38506c61a9430e82e4898f33945124499aaa60d943f38564870b007c0028363050203a441d800506c6007c074838512fa276a1c2c01f075e236c1b1c01f03960b2e00f800501d2282429983630709050e14080e914762144165401f800a03a40a1899f0932001407482811342266c2638993003e09844ce88831329131e00280e9133620a44ce4499800a03a44b04143800a126445880e7121214642a1812910ce503c00f8143050203a44f789f113a2279224cc005029a03a40db82810abe140437c86a109271a5c8b44143800a03a41408143144a282418289fa828700140748281092646cc405918b0286187c1c24143800a03a414084932366204c3d3862b0932050ca3b449981ee03e4057809d260221141a885251365124e4e689c3060a27020dbc14d0092264a08ac1b7022a29c2241c65518e511e634984ae88c30b4ca75445b8d62227a222c69511f90ff61c681cb113500161c0800487b71bfca4943c58a72131a1dcc54709250eae1118970870b0a044e9436d867e2322192c3b1214d0c4e1d083b882030ce408043038a720c0a170c53928c10b2e14087d88517153ca674275939207ea0a1c143130509c60f985cc83ff50bc0ff425b8f321182116c535000d073e4a98b82833b059c283414d857e1ee20a1c44d090503a60b380e8822b06dc48740f3a2263c9425d9164819b0eac0ce40a3813613e443580fb014a030447481990ebe25e41fe83ef0bfe10e2002c005003e028c5958b4d01e62d244148b4a8147033400280a3003e14d408a86a1122a3fc40e784f9029a152c0a1414d829a2a4a0e7c0cd000a045429a80a304b6050e39d8562822b033400280f30146007c54a8bd7189a152c1c7862c819b001407980a3003e157c08a862b019a073c48a86a109f2026c138916522d2050c33b811910d603ec21c806f0b09073e026814da366204c3d388150f7e18ac1ed849928ee152c54c40cd803e028c0028535022a46cc40588110f76096c0a694770f16026c20488130ec2059c3508915039e03348d988110f7620541c28c56839f096c31583930a6a29cc0e78a9b153208b43a184ab08aa1c6c465836d199609d40f08082829b096cb26804c822b14d400280f30146007c2af8bd7297e1a5c408876d0516013404d8115189e13e462682cb0286043c26394b907aa47d4577414389f2026c0ce81990286053c0a683530b0a0f0a08ac09b003e03cc00280a3152a0a2c5eb8393189a14d42a58865297e204438787bb10161f0434b819f124e02cc3d784ab021e045408884bd1896111423c84d5025204cc0cb870106421e34a7186d885972f5c34b8c530c7a1bfc31386a122ed0a2e5eb828b189509c631e86ff0c561a8448a917684b715142a58a9a845b29cc54d869b2771081620d82350fdd07e61c781e1064900160fc800501e6007c102822d0a662d12116c01f071a072c2a5862d166508165c98b2e83f3001405180f314ae081452d4005862623fc18981f9099203cc0518167003e096c22d91b3102a205c3df871305c208b41e282710d42291c04c8ab70d2a143c79c8e1d01061c740024271829e2a2212dc31303f2028c28891b310221db4138809904b60b2c34b8561009a13e4478819911822a2a2b0c28b156d0b2e0fc825b01460c4c2888271013246cc40a87bf10261e9c315853307b60b2c02680af09f22114478819b03320c8408794611511096e05181f90626144413891b3102e1c4c40a87bf10261e9c315838b0286053c0a685850596096c54542cb87b60f0c0264271a36620443b6862b0596292419c869703c209c2165d1b310221db41658957148d144618980a3003e29ec4ab8a788a1f12642b3445ba36620543df859087b7126429983d711d6144422d43658a9224ca189c01f014603cc1b281cb0a960e2c29a83130c5a2fb21b2ca77155e1df434d88110eda1c3c1658a4501320f6c19c86d90bde18c435c8a8685971a6c1c581e1066a0b2c1b28ce087b70f6c29a883114ed0c4e1d081cb0625096e1ce96a883f3143c0518549071603cc00f855f0ac2096c45f81f884b7007c05180f30a1e15842a4838b0abe096c0fcc6f90abe07e44b18ff484b714c42998ce517d907e61d0855f04b607e44a080d302520c8443584fd033515862a485350ac61f7c3898897119d143e0e580a30a9203cc00f855f0a6a1be4350879b0ac2143c3be880b1022205c8c587bb0e261eac6888abe8f5718ac34a8ddf22ee442494886c122f6232c2558a7d074620dc19c80d921ee0d34525450f955e29dc2878ab08f371f5c8c9877da3662bf44768a768ef3189c85d47738caa202a3b2c6550efd124e24988e0864b0c94b0344c78d36505493a84c6891b33c408c82d881e7132c1ba8cf10232033c0648541014603cc496891901f6021ca0280ec81e7) (ReplayFast.packedGroup 6 0x16002844e8ef700143bd48d3800a234a324c0050c91001e002800691170014445416d800a05b24a6c0052905250600295e6927700145fe4937800a54d2499c0052be524c6002957e925f0014ab5492b800a54fa493c0052a85243e0028c3891ff00144d148f1800a273a476c005165123ae0028a6e91d300144f144a1800a1282472c005131123860028c88894f001425344a5800a129246ec0051721236e0028bd0919f001461348cb800a3072464c005182123060028c7c917f001464748b1800a2b02456c005146922ae0028c349143001462f489f800a2f0244ec00516e5226e0028c9c912f00146404883800a2b1243dc005192521ce0028c6290db001465341d1800a0742432c005155121560028ab290a700145474851800a29fa422c005153920ee0028ac8906f00145084829800a3142411c005188d20560028c668fdf001459b47e7800a2fc23efc00513e51f6e0028c008fb300145ef47d7800a30123eac00514711f3e0028a028f93001451e47c3800a28723e0c00516851efe0028a5e8f7300145b547b7800a2d8a3d5c00516a11ea60028b768f4700145b7479b800a26e23c5c00516311df60028ae08eef001456b476f800a2b423b0c00514991d6e0028aea8e83001457b473b800a2c52393c0051611127e002849e8e2b00146504701800a326a379c005185d1b860028b108dbb00145da46db800a2f1a35cc005173d1a960028c968d3f00146524693800a30f2346c005145d1a1e0028aba8c6300145fc462d800a321230fc00518ed16560028c6e8b2300145f44571800a2eaa1f9c00516b50b2e5f083af059627d41f9886917fd0b2e1d7857118060014602853f281e2ce41678bf319e2043c1654571800a30142a6c53f0a990fce0028c050a7e0fcc4fa84d3180615362ac84f70dee15c2269cbe11a9a2ffa1f9c1c717c1067632283f3092a0672039c07300ca10da133c2671f8506762a686f3103e20843e28711033a134a2b3c137055115962d7933287071b6c36e816285af24c4306426383da0e548e582630e4d0ae6034840483df0e541a781ef05ae0e0c2fd82b90585158e29f94f08ac300145a186bb16e5157e5d793e315590c962ec83248a9755dc8f193eb1715152629e92a485b30ec44de82d88a8f01bc81a43cd879a3eba2a2c09b0c1914d620b804c8a6714f438a4511a95e5002287c3a3185a0a545dd450781323a4a266c005166e50545b744c58aae5472249c697129d0af615e868d0f9e459c8b143c9a3c62094389870c8773001459b8ce116dd0e9e4c283a7228a106488843a7883a59ca1c2c0050d421dda19ec00516a250c45ef4335800a22b2194c005089e2f7c19e8af685c70014623833917d10b3634a869715bd09fe1cc82e3018609fa0d2c0052c5d040e002810281c303840d242cb8af22ffa14dc4fb0ae908e61588329059a0e9a116c69922d2064c87b41f98aa2067c4da41e7800a2bac3268b08839b1ac41d794b083970ec4107834d0df2430c26684930d0e180434f41c9a4ea0c0a0dbc38d0dd90536b5786270c4a2d7a09cc32902710126002804882870014acc40e98c4e18945a440498b2a2d0a00fcc59000b050c00f8005053601240e681cb1a9e03a40db8511132503a600f80e905960a6c02481cb039a00144cf829b003e460402481cd000a08b407481cb0286143c265837506e203241d194150772202c408804d23161d6c4a6864307860a9407d898d040601dc19a823881d305340e481e7003e150414d9181019215240a18005009207344ef8a331396157407441e7800a0a6c02481cd282a1a6c405881123161db4a0084c48393053414d8143000a01240e689dd145a1ccc515961913f9053614d801f230215240028049039a072c1168991133a0acc069889081d324ac43f4049809205340e482cb01d107260028049029a00640a18a0e829b0a6c00f80c91a9e4604678810f029a07245398a53152e2a64a0a869b07722044026876d078612fc520414d8536001400f8cf1021e132c1c3837106e646046a780c913ce265c1168a0b1122034c50694150d360ee44058811009a463c8c5876d078626b40f081f9079227dc19093ca8093053402483850286141c46a81e7170a1ccc5ce45078286317439986b91819079ea0a88d51016462ca0081e6870b053402480050a0e275a0a6c005029a0a6c299838513cd14ce00285350a66001414d94151016462ca008a0b03922a5a29ac29b13ae07245324533853628340e48a988a1b23ec286453186e20702278c4f10ffe20048c5876b293e1bba288c01913e1143e4ce8019145914365d086451731141e5059401103a2b9c50644d58e82208ca4644c78212049a262c143003e27846788733021e32bc4ea44998bbe0c6a249c34d041e541c18b84cd029e4df21fec06502bd06a696693cd03510f2634d82d10ede1db43d48811098614341ea861d2d710d8e1b9968c8013002490942e58afa4d020cec515090d050e1b1814305ca0e140ce83c92b5a29ca1e4c36302860b941c2819d074627fc29895ad14f50e1600f81c9039a353c53942e5803e050c1724365867e1e8a1b1c00506c6141c0a186e113cd0d8e0a1801f000a0d8c6a789930396279a1b1c01f05cb0124165c0e711210a06064889100c603ea0a1c4c9000a157c37c8142845b263c0e589c28287))) (q (q (ReplayFast.packedGroup 6 0x198c0a44159a176589c85941538cba1bec85f40eb8cc602c407586fb015a0bb40a4c9370c7a455c24a849b11c103ae0a484f7281a198c05880eb017a1b142c993e30cba0744200864702a6143cabb88210ff219bc358913f22de104c2834153892a578c3fa917c8293198c05e864727c6197485240eb81d605242c9940d017a4f8c058866311f619740e884010d8a22ec8b7913f0c1a48cc04c9121081e3a4a0a4c593281a02f49f180b10cc614f4a6188fb0cba074420086c502a6183404c81490d8a1254145913f08263a4a0a9c6c5117645ba0a4c8bb22b103ae27b81c481872d546798be2816302c406180eb017a0e7c33186f70e7212bc14a40c381d602c40df93e30cc6054429480eb07664afc06982770e66503405e814918ea153cabb95a5041220941b08b550e261e9440680c324a1052607583b3257e034c05e855305661ccca0693d105822d5c5ac89c511ee2cb2058c14901d60ecc95f80d3188202f41d691e310421d9c058854a829303ac05e8647037e301c0a48a0702b2054c6228315188505660758c41017a0eb429e84ae82a705640a980eb188202f40ce8c3f05aa161414942d5a342301a149c55301d602f4323855b10421c4449280d310fd06760ac815301d6301c05e86470ab6198c2a480bb09b6034416a852d0d660a4c2248aed12f607920a4c1bf029231140948c41033a310a0dfc3a501d6156c0df80d303820ecc1cd80bd052a0f3caf18553104a5694389836107760f6c1978c1487b703ac3318478852b0a5460b43a581d6156c0df80d303820e6c3318c41079e11e461f41c589d6146c95240eb81d615c40e288d907e50716411861f074603ac2b881c511961e6410fc37b07910716075857101ce0ed41d287c3038a087c4848897027e051432688950b290e96411839d07260cb41dd877f23161f8430f40eb87b6232c1d2882309fa0fcc12e862701d616441558d4f0f8625cc2ca44fd90460e341ed88cb074a503c8c080ad0a5e16543e18625065a516a1edc6630abe164434b873309fa0f6a2afc2890cc6147c6a7863d0dfe24dc32e852922e912be05e8553095e30fc31284912849152e9e88b46895f02f42578295182912be3fb80bc890f164c2ad853f0ebe047c43c887e83a3503405e85f10be607445768ae5073e0a520e8c5f10132198c9f185290be6059c32e81b11f563904041871b0e8607421afd3fb16d90a2e35886e8827b011407d40bd817a4f8c331813d06be277c5cd8bbf07460a2c5c683b3257e2ee406983cf176211e637b873885170e8c19693eb104a1c4c386828a86bf04f49f18b9b017a04f41af93e313bd0d7e9f18733171a4f8c19683a317720f24145d3d1164904f605e93e3027a0a2c1af873308f2001c4ea853d1a7227642f8832f0d661b5c3ff918b0fc2277223cc13d05160d7c39993e327a214ac23c832d066e2de223cc3a308f22e2c1e48b1e88f323545bf83c916390d7e05e93e313c20e8c9e88b2706be0f245dd435f865a0cdc5c782c117010a2e6a6813d827a156c1d981c10e664f8c5ce8b9902520676358828b0f8e477209ec0bd27c6275c3318b851732143418a8b9d0fc2207c3878877172a0ccc359861a81b70ccc1af40bd85da02f49f181b10abe036c3de8bb281b719149f1940d1712067409e881f0f8a4fb45d184fb257902f62c9940d27c6036c5c58b8529a602f458f40dba7c6198c32e80db08f21ef45dd4479a7c6198c32e80db17320ea4a06854b034320748c98d0c81b711e421f85530c8a12441d4819d0a6e059c0d895e329a60f3c41080d30e2212bc243805b0fc61cc40d08d3103a21ca406d47e38b264f8c05e8b2688f3191424883a9033a4f8c3f1847917391f8e21f85530a6e36dc398419da7c62ee49f187e3281a2e341d4819d177e13dc257854901a60f3c5d845078a0e18323f1c7e327c62e9a3f1c66309f64b1226bc54f0d62135a1afc6b307521a543fe93e106be1ffa066c0ef01991f3609790810f8e0a2a0cec6b1033913561d084d52a0918fe34b8695166515a62be95c6896f48642b4445f8c4a189c52b43c78c7e2ad2131c12f02622a420f7cf111f5205d471f41ed91ba23540e741cb9f5e39140b78f568243241c7df40b9934e02e470c81771be502e60bc817b1df9023613181ed03de31c405c808d08bd038615a9479024250bc1cb83c6800b0dec14280e1000a24ec0e544ad8df21a8449d900086f7040c00388370672353c3ef42158df20692081c167126224ac0818733095a0d1419081671262040c4958733067e1f6415a9463076604a47c69597042a4c1c1bd44ad868a21cc3f1801f0d62258c3e2881f0f9a500432184b70d71040e1a2833f0fb2059c4958931108a155c1d78103095a05dc6a78213105222843d586952b5e202c408918f0f7606e447e80d32c8a208a256c4ad1089040e0b3892b068a24c419f87d9056a0c8409481712a0e040a256c4ad0205258e8e088a092c311fc250495b8b6616e433f471da0721c7476249578662232242bc18910ad253e065894f08e5254e1c6945a929f4e94afe494d8c4e1eaa10ec08701320872473c6970fbd212621788488faf10644a644d387621afc473444f81a61b2a165c2cb09a6300a165cbff05962a0439986f7089e1a843c383550d2a43da227cbff17c21f5c1658a81281a2f4c3de848f1805) (ReplayFast.packedGroup 6 0x1ca48e793d11a9e2d5c55286e918d51ca61bd834502211c5602684510a221ccc260855b281a14fc281856e8983225c6a688c088a31c5426086b30d2e114238ac6b3065e0e349f088c089831acc19787150222130238ac04d02ce14fc260852b0a064a92260c38d27c22f92199c3330d661ff4a5888010a121302388c34307461c4438a91cf18f51c56388838d112e0e8c1a1804d27c62ea41dd877f2316500463a4711871a335a386caff1a9a2c02374c3a110810cee374834106761f62374c741066e1df236dc54f0d620d140ce4511980e144454286db13f20e843749269239e3062288cc17180e232c9f18b87071a144460c46e9919601349f18b870dd2500460b46e9980e20748c994f918311b6e0d8804d119650cc34946d7940e301c9d38a928d6b0e8c1c2469f8cf20382349c6c528563eba148c43f0522528204bc09704b10dbe12e836e8d231a5c165455d8d6623220a1c1432c3d0efe29583678a021be40a183be84370e341c987aa8093012446d41bf8c3e208caea88ca82a7468ca44414d813a0f0c30280f90cfa19fc07380e308c6250a09ac289043654f2081c55d01c655b2070c13501c21a4c08187c911aa1a7a09ac2cb02061f2409a8815038e20ec295886d0d3e0384a408692826b2054070869302061f24668877f23164fa438a410382060c8409a82cb285e353ca3c88150f521a7c49b80af06ce53e209ac69f026a1b6c40a80e12c321a4a09ac0e10d260ac4081832101c21a4c0a6886d256203843498129026a242441d414d999a20ec0708693102a2e9434f4103827e040c43688150a9e038434986bb291220748c987890f52054c32682cb1a9e0532081c0e10d26040c36d8ccd10760adc165945f02a7505434f410382060a240a9410385121dea070c1030d6a20540df883b038e1f2407082cb0672087a081c10305961ad440a83390d21040e35a80e102061f2235ac6b5037f06fc40a46b58df61ad43e4834b03491ad640a883b038e040e40a8103037e20ec1d091cf0d3d06fe39981bf10d91abe1bf92ba8d5b0a7c97546a59192342443946a389b620da2f1c5e3080519be787866b1e211996126860c88f3021c42b4449a0c2112423c8e6a8c8f02449da462da17242f4333909e8c370964a37824e8c33485c90d45d18ba205bc0b58ef88ba33cc40ba8eec8b9b04bc0988a888b7f05bc6f945ad8b025b322cac72f2029033627d89190136033407c45938cea1bd22c8d0ad0cce42ba263c4c70a59157e3508f548a97152c3138625159d152e0c3862b15a508ce1198f848a6b0ec441c452188aa14847c445298062115420c83df0a431e4425341e38bba078a28ec5d1268d143e3338faa8a1b42fc33286670cd245b2187c25304b20c3c95a45079ede434c0b98e6a89fb0cb419b88da89b71f6445088d51191135e1d183ad0d71135634b8590895f1be449d949283db23a40f6889e870b0e2c2df83bc843f1be41c240c5818a0516331813f8df603ae3bd95fe818b05141c6813f01d623643dc95e3103a464c68687b704e21f0406288f1065a34ea062c0bf01ce242406282d2828b04fc46c87aa827f039c00c890901d6087c439813f106e05142e688c8828b193468488291a9e1f6209fc613028a04fc464864d095e20a210fc0190c4e0e4c0f9821f1136352437385390e01087e1d1821e895f02ec45444ab8c3211d223cc4111d05110e027847f0e8a110a224c41d15991116058862c8887104c4b044418926071c48a43db884e4dda1ecc115038e14321d2d0ed02e23de21cdc51b0a410db6157895e86330d6c18c4361868a244218cca310d450a4e69c9324830b0a4c0c28cab109d0c5679a8e1902d63bf216acf3702d63bfa14ac13319450a4e0c282930832102c73642939cbe104c87e428d8266320a145c87926f108e643288230ae223cc30f422d8a3a2022104d00122ba45cc29a9122840b147481541f9921a530a0e8c53d2bca51aa0dec1bd038e061c40a8c650ac6318408781c7102a4f445a9853f236620443dd88151a72111462441bd838e31840c3853b0aa2071c0cf88150ac6043c62d843f0d2a2c120c3cc53029b053400386a51916154c0c38ab527c62edc9e88b6528020e2c159882501a61c4c960880d105e244a0c3cc91029a001c0e383a310d10536629814d026632520a6d4330d4904ce0de8133038a4f4408882cb030e05345618b71281a4f8c1e981011785061e0038479134905360e2811119a60b2a099c1c5016702cc088813327a20e341658339030e0e8467083a1029a46e20c3c2cb0d2e132c67892c506e60dc4350810f032213ec0c981870f5e08e472b8c7f21ca0f4c209831925a64362099c1110596001c678810f0f5e28da088d4cd1a9e001a059c551033e1f241c681112362485429786a50d3e02cc21f871482230e3437f88e505960ce434b869f070a1a8425587af2c7e14e4a7c811103f208b48b486ad0d6a2044678818d0f761a947c084bd0886110409983d8838b06fc26a8d4d158506fe37b8d23037b353434f419d874623ba0bec33f09ad04ae0898699066e071c1d083890aae0a349fa817d0f021e0c3ca81810d5e04ac3b5870f005a0b441b685ad040905263f788f1113a34243e040eb8cc61bec07588d32bfd03ae33186fb01ce0ed407580b10032236443381bd029233c4064885a8293)) (q (ReplayFast.packedGroup 6 0x132c1b9837109fa056c55f44fd95320e8c19088b10ab2530c69c92b306b60d54a5880fb0d52024412086c9063d13c6458948729662afa276d4d9153222c49e880c914b6036455744458692083c24340d9916214fc55b91b31016462ca008a6b0aa60e8c37886430dde1aa440b8713089a0b3c9f480d9157e2a2c52485591a720ec410788b904be4acc068844506fe137c18f44eb99e226dc0c992c483cf079c3c541c983924fea26ad48d10e5130610d80e10c4e1eac44e88f117961efa23cc92708f21d02257c89f28021c0223cc92712ad075e2f081d6881344d48a5840b22290e6e208840d22190b9e2ac839b05ce07e21b6c36d03a10d2e0c4818f831e14fc0d58373248a065405b839b08f106260c4834b032a12ba11dc4ad047506260c48353010e46c4a3c85850a36594a03fc40900fd129e20485f68943102425044a58812129a20dc40909490f7620483dc87bf10241ef43f988120fe2041c40901050fde20483f687eb10241fa40058836001224ac4950009106620c8004882f105c0024415882a0012209c413000910462088004881f103c002440d881a0012205c40b0009107620e8004895b17d40024291852241aa138d21704e10006208800083f313dc0fc44438826110a1e4c3a3079112a620b8520893f0e5c555449b805a1f5a243c09d2b55120e0b38a3088bf0464243445d8c26219a02cc0590a3911463388564889716cc42440bd817a0312224c557107d11160558706887f062c34543eb87060faa21dc53f248a00ec8d744398bb6218408a4437a6ee5a9c19141c389fa070a0aec15d01ca085c29a43f38aa61a1a1e6c3cd1e650f5e32286e086bb032400343038af20c0c34a853906ba1eeca1e43c788be0f1a1dad2b7076a1642149c57705250886293946508ea13b422386bc80eb01d4052822101d90ed695b86690cd642d20b2c00f02c90ea60c2935b0cf90e9e04880890049019603295812642057a078c843089602ac07842d585aa386a006c00d002a02821c2c5f1000902c60588fa686c302ac07b43478e12486a199c5eb0bbe0612198c01b002a03b2191c3a708760012182c49b00090a461489068860317cc1a390f485e72a7c0978c64852b0a5463042b3963604cc57c41ef83de0acc3338fa31c720b8e0ba8f0c85673eac72081751e250a8e3358fa2852319a4837428d8b7249ca138d34926820a8a000c49f11161ec400094ec84b7212442e83ee8303071c1d0818083e707cc2004239813621ac27d891901ca08e43258a3f008a592433c42398cea40d40df41f3a06a566c90441cd839a0d1c1a1833113ed07361b08e2e80f301e400241c38f9e0c8c3ef41bf8872112400240e792b64c9200cc271076a039c4848019037e070c28c88c529e106fe13881f3121204a400c93e3039a4f8c00c81bf01ce4f8c00c816711b2052444884fd07460ed40e18543121204a411c88db121e23dc4554239847221ec3ed91b30562202c8c587710de20c0432187228473342432687e6839b1f7c41b87cf060a1f520dfc6a50fb1061621b8185000906be1eb800482b7153ca5940d58aa20732061c397035d02c67d186691f55023619f86b10a9e13c2026c3a906650016002808d1a9e2f5434b80b1152601346208c430d4250543b98fe881630014046882309960dc41768549183e281c62185030252056c06d8510811b0014058804d011a30fc62093d127c62d1c1798b948163001462080b1000a02349e88b47172a0bcc61f40b1800a30fc0468c41087e4f8c54983af0aae067c9e88b470a7e310c29b80b12986035462240b1800a30fc9f18a93188614dc6208557033e001c4478c450ab246cc36b869510160a448c7918b107e4f242548add26960c3422e408d9046001604683a30e2a030c39f877f2316247c058948d000a285ca198c7481870014058811127a2023438a8b2d071247645aa40b1800a4f441c68167011a02c41d18715068a0ef43bf87812316464c8f186e90185023612d81bf071a023400283a30e2a0d148e7823918d60e149e88b568473001438a8aa50c6a4f8c5ab8ba70ec631ca046c25b0472023438a89990e6614446a595d5142d096e046800507461c5412d811113d20ce48e78a1884b706c404683a30e2a0d1437491cf10e21a84a11877f09063fa211cc715011a0e8c11c8a1b10d231ea11cc38d0e2a1b6c6a68a18811b06fc38a808d04721c44386957101a65274a05873d0d62464ca7c8c7a847350cc002408d800a50cc11c800507461c543888693281a2a9c52182cf19ca0d3452a808d14e908e600287150472096c349940d154e3534552425ba98613dc28d853d09d62a8211cc00528661c4411c8c6d138e2c0211cc7150e221ac4a0580d32ae21c320dfc1bf051a153400241bf87461c5450f8345239e31fa002c61f000a111443283a1009a038425688f30ae21e241f9873f2d56189c3c0852f232646c426a9266800b00142888451000a1444197838d037d0016159825b10ca0e8411c8571000a130211cc2b304b60a2411c425b895a1e6412d82e30ae10ace39483f3095a01343cc86132352187c2b880d30a860aca394c4ad0e5202b40264729895a1ca43c485708e531ca4171c39f05c61302394d42f095b12b402683a306f613068e788c0895b1c54260852b09591ba638a83a30e52473c46087150746) (q (ReplayFast.packedGroup 6 0x407430a81d6810708dc710805300ae40542e5820b0106403c20f900d0b4200b41abc4a70e3e1fb2041c23700ae388480a85cb04160fc40c28a3f202e167425387ed25ce123c041423784160b7c27a901100ae4054216842701ba403480785c9046e0d5c7c7842086af404402b851d202908de02b901504160b7c27a80dd085a403480880ef1d3600c62f984a88003082c16f84f52022015c80a8237085a109c06e900d201e00c4111846901de206c74d872f20321154000403180ae40541058237084e403c2e4842d201a0b7c27a80dd202203bc74d80311f1e13fc8118594846f402c02b825901f2015c80a8e21046e082c16f84f509f640441ab81851f0a05ec07d86d10da628fc80e901b202e19ac79f867913750d5e02b9015046e082c16f84f509f6404420f8547201a1cbc80c848b005a171441a42df873e0b7c806820b06ae403c2138e21005a015c80a901108361fac3f691fd25ce494c226851f02ce166228fc20b084e38842488f3d09c61402248c491000d01d605285c50b9640648028547276e0a7c03a441b88360e7c1ab900f00ae405416f900d0b424044105851f203a13842a3872f20321714253451f80ae405416f900d0b420e7c808820b0b8e129c28ec5950cd6408a20dc20b06ae5964807439f84160d5c807842700ae4054111944701f2404440d872f01c21be433e435785be4034808805707e206141ab80dd073e106c210c0ef1d35000623e80008837015c80a84a900ae0fd62f99014873f404416f900d00ae0fc40c2835701ba0e7c80a85c90f160fd474d8f891f1e1e3433185950cbe206c80293050cb61adc80e43f586ae0b7c02b83f1030a03bc06e439f813a082a1abc2df00ae0fc40c2820b013a0b7c02b83f1030a4034808901506ae3b0c0b68663073d0d5e10584c900ae40542e480ef1d363e249bd878d00c2498c80283f5103611f480c42df8416015c80a842d1c42147416f900b04b208dc210879a85bf1474105842d1c42107c807805500ae40542e4851f09920fe43d087590e42106c29082df04a60a7c7ca830f0692407436686a120350b7e71080550416015c40d9005288e1cec98282f106ae1a5480d82df1e0600a403f4521a0223b0c0b680f50cd628fc80b441b841610b4710841f201e015402b90150b9213241fc879d0f664044397901908fa106a28fc5010a3b082c2168e21083e403c02a8057202a1724808816709f214740c98f03005201f407d80f90e2e4b9c51f92630fda405c1fb859d0cd611f425390190446206ca23451da022405480586d10da6407480d8f3f26861cbc34f4511900a0c6a105c20b00ae4054710841d202112460b78f848417015c80a9011082e1044806900f25da0c744a3901a80af015c807820b1c4210c4808840b08964032105c20b2021122e2268007084305ec7c2420b80ae403c209848b09f610842fe8223041610ac806802d00aa01dc03f897f0e3240648fe849107be113424780068923169490c90168917407c02b900f08261084111842b201a00b44bf8593203110862108e9b00ae403c209842b201a1154105849124d6182480c85c308fa122c250d2890941124602b900f0826108474d842b201a082c2cd85af0a52405c33391e5203110862108f8488871ecc20d442180ae403c209842109f6082c215900d092205bc0bd81751e7a402c7819231001e401476185d7088611342299017092f24e49a74491805a104c02a807d000e1c6438d844d23fa1ecc1ef84a10b3611f447a44218416015c807841308564034016805500ee038407c848f084201f438c871723fa498c1fb849108fa0f7c99e90188417015c80784130856082c80644218b9e175c80c881b2009082e331849b0416405c2e7896c8417198c209849b202e19c480c847d08364a242454057884a489471090110832015c210900c80af088c96e8f3d084a489424b8243200a082c80e801d0eaa4b6417f85d51c42106402b900d1d864c0c3ba8d1f1e05125e907824e841710949694057a5ba3cf402b84250446082c3ab92e7049a388420c9039201a4c0c781448f9f0a388407c80fb02ea05bc781800f1e790e7e37f901e873b4ddc43780f8835b0dbc0d688cf073e0e7445f848f10f650bc2958007038e21521cec8cf065e0e748e788be873f1f9c34b832f0732503c063852f092d06b61b781ad07420e7c42a836b80321b720d6c51110aa06b41b588be835b0e6406381c7035a001c297942f10621f9a288c399018e02b428f81ad06f624ec297945086df2d7c1b7800707460d142888b230032295c0e391ce8a2325bc5ae436f82ce1edc0038111165e0dbc5b08cd316bd0dbea1987b68243241c0908e1b02e63cda158c2b1071e0dba27ecf5f21a6134487844f192b64792276c65111bd09d6181815b953213b453d833902b6296c06c8275158513b654c80d9158622c49e88d4f14b62abca698ab684eb0f2455b415ba7a222c206cc8b101b24f4452d40d982b62a6406c8aaf09fa29ec2768a4904ea1492276c4fd14f622c40ad8a9901b22abc55b85530a7a0e8c1c584ed133e0cdc0648cf109960a043208891078603ec08784930d420dc41ba80ed01220e9c04684f1296243bc30c86c902122afc354856b09e5056e0ad84fd953203646a78aae82b70c844588493153203641d18aaf0a7a2adc2a980c919e2) (ReplayFast.packedGroup 6 0x198c05980c919e203ec37b92c5045a06448ff80d7885a140a059c0af01ae0e8c08880b30246534cb088bf6824702bc29f80d70222503c5b48b3507120ce469d40d7816602bc29f940f01ae2da40d095e281af0e8c1a288a68167321c057853f281e2d841e48123068a04445f740af81ae02cc0c780af18ba036c60740af82560e5c29b8d4f01ae14fca0782c1169e2a6c6278c5d0a721a541c9862b015e35145ce86430cd9063e29f812b29e2047429b81251a9e035c059940f02520a2c0c78b4f1536313c62e83af0aae14e4ad783930c56202c6a2918b0dde1aa456d85d3094d063e54d812d181d04ae06b812b110e14fca078b4f2b5e3172057c53f281e2d3c12e84cb1e8e313c057853b0c5656c2095c0d718ba2e7405980d70a7e503c00c8b4f0a3a2f7454d838f02260cfc0268c0f2b5e202c408918b0eda1c3c8cc84bf05a21b643218af503be17bc45c825f041e094c1ba80ef1e8d035e0598167068a035c1c686a10f9604ac0c78bbf0032056c2ab81c710962eb47e084b91865063e05983450746047a095c0d70d4214fca07838d01660d141d1816702560d7c405918b0ca504ae3e5818f12ba0324838878101f60d6c1239193135e1b8a06bc53f29e2492c05b8537024a353c059834501ae0e8c0b3940f033a063c095848901ca03e4045806700d211bc28182a7252e0e7a0cec38d068a2db48e793e1038e22043928a5c831f2224395851a82570e341a28bbf239e4f840e383fb0e4a29b206bc0d70166071c1d183451fd6473c43887651931035e05980d71a460e8c06c8345023f14e467440dd8cfa151c0c240d798ca0e8c65180b301ae342c16540d781ba2b1c632853f281e2dd405982c1249630ec19680d681bb328c29f940f16ea02cc6328557036214fc1c5812b038e0d143b482cb033a47540da83d329e214dc3548129021e2b6c21c40d7815e03240c380d70d6a2f140e38019158d02ce2bb80dd194614e408882cb23e2202c8c586a10d3614fca078c9f0e9e4fa45e283d300322b1c63286f709d602cca5d40dd822214fca0780dd0232047c3e586a10af2032405b875f115e03e42c8806f09f6043621a81bf0b66096a06ec53f03560e1c1b88373248a02dc6788111281e1f2c3508889053603bc04c818f115e026c04381a9091e0374204818b021a12cc372880b231610dc143853f03564b041c38111281e213414b855328020feca44443786ea0dc4abe82a926a626f2204c43708110a6e92280b719e214fca0780f90b22336427d829b2ab608e4076459181f2123c03a806f0a8e078c202457981f624640c89377002e123c20445778222283c1d189f1118e33845194385969e2f7450794ad10fa2bd41e183848ae3032467883c328d603ec0c885028acb120423e8ebe8aa3384420b8e168a9f447c22b910e8a9b153c2a68419082e39422a7d0c91c9a001486f454d9c92107486545499eea10647b545378a7e09ca203c40726920c5a14bcc0f18ae2a6c5a78297173914d60ad8a411a9a292a294c5290816104c73345299cea1064882407580ea44b473f840f2219149620b80051cfd14868a784191d11147e20b80051cf514765ee869918b9146e6748c8c8167061c059862b16e914462ab84a289ff106488944e9990e32d461044d3a0225a7c01b8e5a80eb01d488084131cc501d620c8074894f241462b44a3865e4f92074c0e909462d4a18ac315094e05d40b48e04894f16fc77744a38c4e18ac0c3449189a603b2247d3a908de03ea0b2c0ef02c9122e83c9095083238ea221c5190a36110a1fcc3f909163f2c2058fda8917105c2088fc488874a9c27444218c7a24dc85d417da1be432420690d0811b05f40b4808c88374214849840f1c8d0fe67eb8fc7081a3f8a1fac98b01f10fc600380e1142614f437b8133290e28ea1cfd0a320f21034844435788fa11fc76d432783c2009a0d6c1ad1051070e0e188c9064e1f62187c8630d0d0b7e34a8af2857b11b433b8322846f4d6415e420b9f5e3ee43688fec83af47949924009a74a4dd4004824e810739942058e7280eb39c42058e7e80e71b1c3074057863a1442027cc55035e312a013d0130003015c80a80010be608dc7108057202a4044000866b202e013c0c28a3f1d36009c80f900f0b9216543318d191d8647ac80e8d330ea24012027d011046e388416f8057202a00047c28595041613d427d841f0a8e403476183f509461134003816f1e7a01cc81a4001846e388410582df09ea404402b901500023b0c027816d201e107c80685a1005a4d24710820b00ae405480294470b960d5a000c0010106403a000c057202a08dc03a94470446206c000930b243a4064710820b2022015423e83f708861e72041c23700ae01d4a23820b05be13d49a44075846e388410582df09ea13ec8088057202a020c802830f1d36075c807841f240a01d48068f3d005a1244226883483af0c3c74d8083200a08dc71080010416404402b901507e2172402a8185147e405c2ce84a725e61fa40eb9018861f020c80282371c420004808820b00ae405401384a9201a107c80785c900aa4e6403f90190e2e075e40d829f1f2a498c187830d07f258c480e4083846e3884808820b00ae40542e5805301063a6c0138f8f00fe403438d92e7083e1ecc3f6900f094a129c9cc84570b3e1d4480c90172036))))) (q (q (q (ReplayFast.packedGroup 6 0x4c94278850c86bf0b840cd80f906a303ec19d804501cd0cee20d939707510b860ff833b05c2087a0cdc19b09ee1be2173c60b0a0a12620fcc3290932181a0cdc14f03f20b9c0cd844329861be2173c6f9029e0b9a19dc34d069507e60a7833b03f21be219ec5dd0d4d0cee35f86a68653183401b860e85db07fc35042e181320ca2162ce75226214a420e913b027a4dd2160c3bb0f02464c8d988e110aa25941b542ab803e1bcc3b48686851f0ebc1d188448517007c32886b884ef04b442241518766012422e827701be0a2c13987fb02a21e3a145c733028e1a8437c893b0a0245a213ac37b043d051e0a3804901320d3436a418189ea198c05784fb000e035627d84c90cc6132c6a7811d019233c41408387078603ec08792b906b601dc2168431030209d41818a0d0fba256406a41818d42120c0c08493219a439487984a91d5506063508181025e24547b241998faa22b400388b50391043607d80c101f206643af806f0219062604c818884df01bc0c240dd947e037212ec0b70cae1612117c4c3097a043c28a83cb034d07b619082b706f5079e07d81e1947e0c8a0e9c69502b5049694b80371f1502b61d28fee80930124056811d8192132c1768cf101f60dc4320803b002102b605680490ab614fc22f92450356030405b82d30a6102b602480ad0ac60474092852b10f20a2c03280f8815b02b4003835b09063e720e7c53f06fa0ddc00881aa833b02e4729800f02de3d82091c1230581060e1ad854c815b012429f80ad1e8e06ac0ce80ef03064de20cec049015a20bc1a884cb000e14fc0d58f4701f2003c09a817b9c6605bc7a4413582f605c46fc40ad80920dc49608c1f015a4b0406f8371183e1c940a880c1087603ea056c351015a001c09a80fb034605260a4817b02ee379a0a4ce3302ea3c1a09ac0ef03064912056c0c919e2060c07d404980920e5c10a4049899602b409a8149000e00640e78049125e0d0422e8777089e1b82024c1490996001c00c8049033a073c139852f09ae00641df895308ba18ac06986dd0d9623820e7c0190ede23b41a089650f71067626b962d0676009c0ce83b903c21f9c39581ce833b1c9c3b7872b0eed0526265801905561ef4b16802702921dbc3bb86e104ba12740f341498032135c0a487ef0d1e1e8a0a4c01903c218c40e7865104ba259427389408093132c00c82770206135c10d8149055658b44a0802700921bb41dc878b03c21f6a0a4c21b077e58b41a880270092001c42f814903ce5ac43ed4135815a006409a82ab077e055e13b845d04e6037c28c849f0182055a09ac7410fb20cf401393c527b64c049e1822f0d362282056d3d1230250b4a0780c7015a043c28c852f000e0f4419d95d9033a04d43be875b05c21cea0cec83d02ad04d61e88019015a50b4468833b12060d4435181ed026a514446d869b1155021651f818480f7183401b860680c319e41da80e080bb017403091370816453a030c417081a44aa02ed11721fe1044885405984de068201bc19d0b66180c01b8245241e0b4201bc5b5033a40440e985b30b5e16c430086030afa088c02e90e12216455482d803727361d1c32f806108060bbc77091e500b1017630091e50b6a067480881d30b6616c4301857d0b36088c030840305de4e7c269805d00f6016476b8ee319863aea03dd05320ba4164969836e80b3016473e90e318f24564969914880bb1d4c3a481eb0eae4b9c03d90e520a6438c76b8f5d0c220a3c02e90dd25a6439a03dc2c51cfe3b9403d8fe880c316d40ce901103a616cc2d8822300c21d4c3a4835f20ed01860e9819d044641a4820908700c21f449829095010a3d3c178909f09ca1b1a1b7c6cf20bd0b46168907686bf00dc834939b21390cb68838e77081e449a160c2c122150c1600780f883a7090c126819d0b6a16cc2d785b10c02180c2cd8223004e41dc84e9095208238e416892dd1e9e0c14786819303a609ee0b78fa283a74b747a7909920ee074c1f892d3213e1a042ea827b003a18842bd4305897605ac1f042fd9c1a37e40b48de685a338e42079086858344ac2078e7a85373ddc7f2816f1cf50a1e34b8986848f0bbc07c419d8b5e1804301857d036206740c3824708a6102c353908c848f06c430086030b660a1c12383f101320a5e71a841320e9091e30185b3050e0a5c12680f901f6091c71a841302ea05bc78d800f1ecd0a5e30185b3050e0a5c12282471c6a104c0bd90c6852f06c4300819d030e16d42d982970b6616bc83e84571d3d0a5e8328f9f049e02240bb81711e963c240828584850f180c12dc57d0d4d091e70884131f8906c62d985af2d7206c20efc667025506c630183050b5e18040d881ad0dfe1de20d8c6030b6616bc0d881df000e026407c81230eea13dc24541df892a0c14625834520fa41b420c824d1c7d06c630183050c4e4f440d0c36f169106762d985af2d71063e091866720fe1064720412ba0fe102c84741238246102c2098e60824743fc20c8e6e817b41ec205908a816702cc05e8a9b0aae0ebc0578111189e14fca078b4f0c5232a462b40bd8a7e048c060882d017a4b0417e9378817b02cc05780bd075a044462780d3079e315a091c0af0a7e503c0598b4f017a156c43f80d309da315a088c0c901f602cc6a78cf1015e198c29f940f258a06441c240b3815e) (ReplayFast.packedGroup 6 0x18600986f900c2037642e842080c301840a185af0732031c06e811a82870e64063828301bb4e8c0d3406181ba0184127814304fa03ea0a1c01301ba15a431e806105ae03241e1411b802611dc1328c6881bb046c127806181ba1d0400986ff20e60dec23c80610e7635343c5411b8236460408d8d4f0b6a4f1432382008237046c0098937104d046e13681ad00261bfc0708625217503d601380f512e90376111801301c20374ad08027023603ec11e80cb028a050c11390470cce164c8244143844605140a18e3e828b004cae441438026568407086670b26390208dc2230286037401380fb028a089c08d9046828b088c0a1811b1c7d050e00984968237004c063893681eb08941188e2a81bb088c00985b5018649ac304893901f64d1406e86f50455037600980e1274607bc1c08006818703ec06593448147306c129401380260022030c0c30335004e00980610436028c40593fb1141028e0308095108a462c8cc828b0df2018404a884523164664321867b0cfa16bc2f7861d2a1e1aa41d784d501460dec00983b11242057406e87d90d2e4f6492c40dd872e353c24f82f724e21fc2051c0dd014603ea06ec01300c21eac04a8845075e0324414811b059e21ca009c0dd072a0e04030809506f61be42658285018e22dcac98829142a0cc40fb81a700260fbc13f82db0e0503761c0837b0df201843ec8399018e1a5c331940f034e2284350852f021e0f1475b915d09520a1a061c14f1005018604a83a30df2018433e867f0c861874061837b01ba03d4405918b23320fcc37840dd871a0e8c1de91d50f021424aa740c38df2018400480a30186031633f80f901ba03ea030c6f9001201840ff81a481470b84004406180c20dec05185ef0746025406281c719ba220a062c38d0331028e37c80090146018406286430ce217640a181c7000e5ae42a080c919e20a044ad9303027a07641104143871a0e8c04a86870aa61bc440e919327f6056a062c6f901460184062837b0bde19ec30e93d901e9031606281c7000e353c47340f5871a1b9c9338539018a071c45640c5812a074a030c37b071a0e8c04a8061077a034c3bf918f098a473c0ad40a38012066c0a7809b0145030e0cd814f014713e40864061871a002404a806101461a1c47f88eb0ca21d8c18787bf03860d0410987608147155c030838d07461be41bd83bd23aa1dfc3c086430ef6462c8c9867b0c3a144c29c84ae80c30e341d1800907620b1c030855706f633bc1de91d5175a1dfc321820f042e580449082690df20d6c17b90330c660bb2030c009071a025447f80610c860dec1874061858e02543df83b1071a0e8c12f82a712421d8410b8341058203242a080f510ea030c19a80268013002437c893303da050a004c061001207c40a680c50146051448786f3036e1dfc0cf918b01a6466407c886b0bc61204242818921a106de1c683ba833f1bcc2ab819f0efe1c4c8c7918b0372543c2678517091a233a0a2c38d0f120eec246877f0f02462c8c9950f27d615848d9887a814705140a68189019e03e407d80c90146123c37c833a828b053415b821e80c307c406280950d0e154c429838d094500260f8814d012a018434388eb028a02640044145812a19244b24061829a0e040a6800903120264a918145036e11a49de935f0afa15fc03041b7829a06249df80270df22b520a2c76f0eee06ec3704009829a1be48508e470286002427c841901f6421408cc0c92751002600486f908f241cc1a98143060e0532004c0cf029a1be40a190ab1c8e428427c841d083206948599085069e17ec00440cf81c2051437d81f1071a05340628095036e033c4498686819f03843c482110c4e42ec31e8569019e132c678921906e20dd408c892d055108463dc838d232e20748c994b50f1209dca3c84cc836f06dc37d80e103e20e340a680c5012a214c3799197104a1c4c1dd8321056e06920dbc6fb01c205340db86f30c8a084485f91e50f121f048f787788423038432e87f311b906de0f8828f029a09d404c8211065e06da108c0e11136084442e887a851f09d40a680d32ae109de3c480c90f6d09d637d80e103e20e3413a81b706560f5c35d90bf23ce431213ac89b10661e2a0f8c8a1029a007c29c8095108a23249f49339103a1f648c9942f04364fea0a6c14d003e07c4346414d829a1be41bd9072829b1be419080c5012a428413a8f59051e09dc1c6814d1126214a13bc09504ee2322147c0c5012a20dc47f87cf071a144213ac321215642841b380c5012a138c98c9093218a15741c683bb0efe462c13a414d871a071c189814d0efd09d623e847b0de107c61c680950555054623e847f20de206c764414d871a025432a82aa8237028c0cd40c5851e0256062809502a214ac1aa8274818b02540a88366812b054406280e100920254ab880990df205341a84095aae2038c06f809900320d3c08d819705a60254ad381f0870b11f40954377a6ea04f601f813c80c31984030433786ea22e20e1c16703860cdc0a8885086e7384c0b88e4c860704c4097830315150dbe4b58fb902e63cca1b5c4a107ed0d7e064864114290d362588cce85db1bec21042098c1a0d3401b81f88337066ca25819b05da053c170835f01c203ec07c80a502a20dac20d86a700de1774248893b04110dae988804526ea)) (q (ReplayFast.packedGroup 6 0x8d482d82ff003a1d4c3aa874925b207ac762813b057e3c8c07e92288553100415483fe856f07b410d8401055315f41f642a3800e07b44464293883a442a13fcf6d1f9a05bc730408381061064209910284cb140c0d6826484eb0b5c84b42298afa01ec0e7c2c5039e3a0420a9152839f104485941ab83560aa406481cf035600fc13a422592ce26c41aa421d86b6242c1ac41f5819211d20e7c0fb035604f40fa81cf037e032440741f5834e4ea20d5c1ab212a428c20b9078835706ac19e8292839f06dc0fb839c835748940e7418f879a176a0c1c9392431042eae18584817b067c151408f8d06060a043c18f05a101c60c5852d09be042c032c06510f20ff201dc03b000e09b41ce82b70076001c16090370cee061405e8103010e09b40f881b100e216b416386c1044a163c94888af120202ac1f540718132021c0c8819504da19cc33b81b1045201c418882cd033e07fc0d58469221203bc2c28437043901c60478099010e0bac9af94f70586552448d85ed06f207d449080708453067c94840bd83e206c42db869d059e1a1201dc2c1056e06c40f886770ce640dc17b803b060e06140cf927102062454142827f00ce0224a7082df045212b405e410385a6040c20b840b2271040e8808411223100ee183818502ce040c01d8313803602dc13b410387f2071c0c2806300ce040c15380d9061e06bc556834512ca299a187d07720f6104483a403b830a034416795c300760092183c0d1059e137217dc39d03090bde69682b685db38046fe84171c050b860ba81691c110b5e843840d20ed0b4e8a8839b22590b3e421836112a10ade81b82b70cee0e7c35382c7833e442215bd03712720adc353839e8583067c31e42b78cee24e403d42ab8cee183a154d23307ce11bc1f4857d250606fa149c32d052639742058e6a85470f1c0e380e885270cb4209841921f500ee01d803903fd04960928f9f08a63ea2148c4a50f224e72147c1a723a508de48c80a501f1005e043809b002e08dc0fb8401051d08de04c809b05220a4c1a586a70bce08da149d225052308c404d828f891e073e8449095081641e2004c1cf001102be0578008851715dc004411d823a0022142c537001109fe925800881ab035400441818302002211cc239001109f642c800884ef10ec004406580ca002213ac36d001109b6a198008819b03340044265a90e0022130d2b3001107460e8800884bf0a4c004422d845a0022102c205001109762b18008849b14cc0044245905a002211fcd23001108f643b8008846351ac004422b9a72002200bc0170011089621f80088443257c00440118022002210fc8470011008e01180088437528c0044217a99a002210acf470011084e962800884234de400441ffa48a00220fcd2bd001107de2ac800883e315ac00441ed89ee00220ecc4f50011074e27d80088387156c00441bb8aea00220dcc573001106de2b78008836315b400441ad8a7e00220d3c53d0011069606b83f081e3185c078419fa7a200220cdc93d154600f4a2082b5004106661ed81898a8e03e2059c0b300110576341835b0521055600485e50a7a18bc2558162829f0024494834c829b3ea41518fa6827f032409f41259f0a3e8c7cf8e0d0b763e62088cecd210e425c24281252135035e00480070a7a198c06b86f7290d035e0048663258a00240038cf1019203ec01d8d4f27a2044429e866301ae5ae423888990ad258a42918447045a165c3e9857106b61a0c16e8145859a4392088c1450012001c67880c901f600ec07b814f03b604440698d4f023a4f4429e8663258a053424a809d085a06a41ad86832d720d7c1488d330d5a11a44d5898d0e6e26a20a7c009000e353c08e853d1a7212540a6ca0b145626744f683a129a90516003835d028a002407b80fb00c604fc29e866319e24cbc98181b12d7211c42238476828b0024003813f06ee07420a1c0090a7a176425b413f801203ec218842f03a1046e471800881c304f40c240cf8012003c082885900c9031ea248008812b01a481a401f86de393a009d4111a69002610a8013027e00240098261019d0026070811b00121eac2a08d4f0fb2007c3a081a9064d007e063809509960dd46a7801f0436002442280e109b6228445c853905f503860048013129a038208dc0130c7a209a06ed3490309007e06e80090026038435c86ff0c4e42ec9568cb9003d03763d58009818e004c37d80e10436025400480dd0c4e1efc3dc81c7230d002600480132166038485f8669214103ae33490be818f031c00391810026038406388f10c4e20dc04a88ff07420dec4a985391159037600986fb23ca47bc85d40c7818e485410a40c78702004c1764009818e004c00480eb048a1be406e40c781d6002411f80c681d7004c37a80130012177c304934f01c242ec850866723ca42fa030c6230c4e07a2004c01300c2050c2da800901d649ac08d4143818e03aa08dd1e9027d031e0098399018e460446b406180c2092c04e824d01d6004c194800926c631a2075c00900c2004c075811b0c1a051421786ff21765ae449b411b802600dc126809d03f103ae00986f500c203ac08d8061002600dc126809d0c0e0ca4192411b8286004c306811b028a0bb4217843102aa09742394143802602642a240eb802603aa08dc0130dfe02540a284c12175) (ReplayFast.packedGroup 6 0x2d417c82f520ad02d66769050815324d46118d4d184901d60e981ed006a0e7420b840b08a611540d7801d1fba44dc758818b013203bc7b8860d04223b7c0d980d8806b074c0f6839d01d203ec054844d03a6106420583d502ce032c03a80f31bda00d41f184bb0f261cb405a818d1bfe03fc08b82bf0592118c71140b59bda03e407d844d02ce065c725806b016a03f405d40f383a603a41ea80cb00ea106420581931c960f540c285af01e60aac367808281e70f5429440cb81d2074c1ea8185015203ec06592f10a5103a605480d5832233c205cc03b0a5102a60e9803b082e10641ea81ed01523a2cb5385288153074c01d81ed01520e7420b840b227502a60e980990b5e0b1c3054087805203e49cb802900bb0ddc029c2970816106471b40518052014402983b501f24d6c0c2802900a60ed4331813d03ad014e01480510cc6495c03d85dd06ee021a028c6630052014402980a900ba1994194807b21c242e438483c08153014c02880290152017602e935d076902a602980510cc600a403d85dd00ff4234205907c80a30144029c44b076a00a401f93250cc64792028c0290d4201441da80530cd641ec205935d2115014e01486a100a2014a030c03904ed014e1da935d04e9014633186650652495c03d862d0bba077cb3f90688053008c21880f3004610b4218809d005207640e980510cfe06c4350835b0d06014c8388915059a1a545fd86df19ad014e341835b0d42014c34c90cd21ca114c148819f0352409a029c6a10d2e433487285a508a612943c883dc80a3074c0ec802300ee027406180318d060a54024853905960a54089803118ca0bcc0bf87351a0100c616581130062228c059403182662b1a011c1d30046069401481d901f603e4018805100a601040ed81ad0166067c064804903520184013854b078e089c0978f451e9e206c3338f5280c301243508691078e04bc7aa40538062074c01181a506b61a0c0a48f9c80a300c40e9835b0d0638ca018c0f901f6008c01481d30062014402081ad0192014c71c86671966391c0548e4080a3074c0ec8029004600c40288223034a018471c80f901a60764333866b1c1a009c6f382fd196207bc71e81490b4e00cc9188547085638ac71b8e3508a64e743c687970cbe1c2c98293bb03d20ac40f5406183a606940ec80608063076401880518c8e03e407d819f0192534410082e52cf500c611181d30046069401481d9004e00c403085a7005603e40ec81ef0a8e014402a807f0e3247f43a481e90c520f7c05c8175029a10ac7cf40b99e1a3c24215866e806300c407c80fb03a6008c0d280410192014c05c816f02e63e8c7ce8fad029a5a841b481248173074c0ec81db0abd02a60f88917098d014e0e980c9033e076405981a500a600a2030c0b3033e33c4029c1c501d100c611180f901f6074c011802903b200c40e98023034a00a40138691005603e40ec81ef0a8e014402a807f0e3247f43a485ab1e1a19bc12a842b1e1101467d081751e1500c6111804103b61a44013802b00c21d34973807f00a2014c02a8f4d26923d12011c1d903a600c405980fb01f2030c02081db0d42008c7068df91c8604d40978e33092609141aa402383a6198c01480230856181405c40238062074c46895d901f203ec0d18585004607c402081d9016603540d686630cf2151c48b967b098e009c6b092491acd00c633180290152379c786849b1e12107c2158f0b1e1e492401380312cf502a60548028817302e424d835b0d0641a205cc35b0d064192054c1d301f6030c35080a905fa38347218149122a0d6c1aa830d038e1b0c2498647048902a6061866303a605d40b581791f463cb47ce849b06b60d541868f9f0d861f94018d457258500a601881d903a602e407d80f9018601040ed80a91d2200a47bf40a981721bdc0e988d1006203ec2c281a30082032407c95d9004602a433c8605024502a60f8866303a606b40ec85470cea245c2638cc71b4e37349248d048047067c011867b047e03b405482a1020d02e6061803101f602e401886f71d223ca40ba8ffc817300c40ec81d301f202e418a835b06aa0c3430286c30cf2151c0c2967b01964b0a061c1d30185048e1ad868303a603ec07c8fbd033a030a018c431085a00c42188427215a42648468ecf02da03ce33186f702b100c6350809d01de42dc166907d215a42640188ea4818706040d2402f8492030a00ec02f003a0ddc091402f803a00bc7378e7b08223a22017c02f083a104c89b402fa29e1054895401d805e007428f8520805f1774123402982de3ff200ec02f215a04ec907802f046a445c82a939f1eda086c78f802902d603fc13f859b0b6216d488e902f0592089c3a581eb01e61d1c969865f003a42e213fc5dd273e3db4b5384c9241e41543058223221613fc969871d05fe42e210dc02f222e1774910827f046a442c27f821b1a9e234213fc02f046a22cc88b96a7273e442c27f81ed04fe001a11ac02f1cc23a2409dc5b307da4882017c13b1cc23a1415484e3005e48ec18a82a2805f0aa49d28e270b46138c70284e1217213640fb8cc70bde11ac6f2920f005e38c43da801d0ea61d240f582bf0d9a3a3c8d3834682770a4c0d582a902761074271829a827710748a3841d056e0aa426484e109c64e9485c8f7720225a7c90780510b46))) (q (q (ReplayFast.packedGroup 6 0x2bc23280fa815f1374281409b80d2026a050c4ef06b5026e211803f013301cc050408380f2021c041408d89c60582041c6c50c9e382a03cd0a101d642ca039c0170376002c37b401780161bdc041801703a6073c1bb841a802f002c00b809b013207b4306839d00e60142027c5cd2645013603c804d009e02340578d4d29021f345ec8c0b02ae2a5a057c079009a02bc027408d8d2e0e4404640af98aa071c06c809101760304122404f80160414505404d801601340038a2d1416069c13e81f7036e28ac34a94f9101620448c5870f009e1ccc4ce835f0502132c0648cf123320dd407d864311724cba027c8191d6627f2026c079035a02cc115810118aa1a5402787331816036c0b4804c809f315434a853900162a5c2ab941b181602bc5ec86a1067e044c14383c50bde12b41ea8525009e2bc4081935d06be0cdc2654101838e0e8c1a28101023e056a080c733017704740cf80ba80f301e4080800b01665324082cd4d145501e608083a300160e3403c91cf27f6043419083451032202c08287330a1501e608081f7021e2ee403c815b0e662bec61586b31f5e13940fc4079871a0e8c0058a2b068a0ef43c2875d0efe462c8c793a70aae06d4a4e950f233230ac09480d30d52190c22481ad055a2c34115820300f208ea087c101071a0e8c0058a2b068a0ef43bf918b231e07dc087815b293a46640698643035a098407c80f72b1e3e7411580390481043e080838d0746002c5158345077a1dfc3998c2b027214ac5fa410d871a54449fd410593ba21a45dc4101835a002c50580af17b21a5c0828c5702020d9400c8b98820b2f6434b833f04563154350853902263fa41438417078902be0cf8b4b072606b4331825d072e353c62a810f189614e434a95af039218ac4088813015e1eec3d3822b009e08ba080ca0b2b5a2a5a07fc1f704c103f6258850281e710c411840e98016039c2ff81fd08620fd433a8f5881cf140c0d540df860a097206ac34904ad011e0ec80290b1609e4b14401d8022002c341842d0862198c04f40118022007400583c30d06037c023409783b607fa023c6a1088241c200ec00b078603ec049801104fa037c003818101aa07444e481fb0a86108c00580071392069c341828b09964b1c55c8387204a13f41d7801d0d52054a008c0df0016070c024821503fe18141b888d12bb207040088047012d037e00583c306b503560058007030208c2066d10925221b02065c6a1059a43da062c4811da902e623e84851dad027e74b8fbb1f6e12a47d9401d93ce1bf44e1400b842e027c00e80cd06a6051c0e9891910d606ec136800b019208e2005c1d3002e08dc00584610219027e00e891903a6005c435826d0c0a027c19185471149027e00e81d3013e29a2054c0b91f5d00760d581d3018a123c05481950132062c00e81ed042e1a8406a96a72636032cb3f90e51eba2c0c3e540d5873a0142065d31b213d031606a80a990ba074c24781ed01525a9c02940bb868a00641c680bb17161acc9f08bb881770e3405d8c21034213a4080852b17d502ee1c683450e562cf435993e116cd024602480fb01ee07fc10a809101be0dc400840b999aa3cb205ac54d02e605c42a88372810f098c61d812d158d011e0828047004901fe06884dc80eb381c0ba8ef080c305a46fa404580c24d4407d8045264a160494793a900ea034423581f1008a039c114407589c65a142be807a80c301d40c5800d00c24b8a03ace2d030900161768549000a10747b44035806a05f202ec05d1d95014e02982d080bb1204095405180a209d202cc0f901ee01a45464057a47219e2028c30f0816105c8454043808601fc22b805880873a7c2058ea0806b01d4205841721a900760e981ed006a014400e805706ee010c04c8ae300ba22ec22d834320c901761bb90828087074c0f6804300af074c02b819100ba33c4247408383a607b41ce405d83a607b401a839d061d015e0e981ed05f6074c08c80fa803b01440e9805d003a026412c93a50105007602e8051006a07b40e9801d00f6015c041c1ed03a60bea03dc13d2649007602e801d00a207b40e9807b01f603e42d682fb091e16e42c694730cf101ee2bf857d00ba0074028803503a607b415c830f091e16e433c86610b5a0b6203ad0cb0822431a02ec05103da074c02e819103160264065405d83a607b4021d6a700b9007602881d3003a183410480370132052c0a0861b01f603e40218a26803b074c00e848f10ba01ce0e980d5091d0076028803503da074c00e80578316015c187401d83da074c07d80f9030a2014037903d04ae10142f3831b0b1a1c1449c854b003901460f681d3032a063403a848f010e014410482fa80a3021c0e98075091e06540f680510c1a0bea028c1d300ea123c0ca81ed069e0bec04381d300ea123c0ca81ed2d4e01cc03d808312720144327408783a6065403a848f03da02a410b8086815303e40c280c526b600ec33c408783a601d4247819503da5a9c05c808680eb064c678403587aa00d4b5c81d303da0e7420b840b211601d40e9840b03da0e741ea805303163d340e98195032207b405485b12bae02d405d81d3032a02640c5819103da032e98d8363018d02ee5e6893518460ce434c90d8816b0bc42de86c7016902a60e981950132062c0f6860b0a0a0b9c2ef80a9016b) (ReplayFast.packedGroup 6 0xee07c80fb014a00d4000802903b200240c28063033207cc9a4920b01da0ed4b3a8faf0c9e16a41594035800210c4212842b001600d47068f9f1f52143c24d4035800210c47068001086200d4212800b08563ea47cf80f901f60294004803f093616940928f990cc622142da822324d500d6000842508563ea400584531f3d00ae000809312a9006607c816501f500260e18001035a07e408e8091009202dc060809d001203e4071887904e61a2407880288017002c84a400d81920042005c00b1c720004006808b013a00640008431013a01cc015803500520d6caf782dc806b0004017c08b050900ae000808b050a000404e807306b61a840a24019850a120a005c019001601dc07d80f9001e0b8c7d1400b80163d3a011c001147e037c011400b801600640b781731f6d00660069094801701dc000827b0016009c0618073000e00bc0df400b80e6421c02a827b000e113400080d700ee00ac924807d212e1c648fe939d20ee10ac005400d81860002005c0730002069400381bf0c0a0262002c28506b50006006801b01a206ac0d880050002019c1ce84d90a5a00641d380ab001500660d5800d003606c40688001073a019c353858711f2000490781ab1c5a001400680892442006c0d8831d00ca01cc0cf82732d720894265400d8002019c0d58073035a034407d80f901920294060806f004a03f40ea40018002019437b800c8017029c07b4001801603240328001030a002c00d80d1035606c40028089006a019c085800100ca0614005803500360014044805701a206ac0d880670076119c48e400b803201940008185003600ec339800500e6353c265811d00720cdc005401980ca00040c281ab003603dc06881b1006a019c039867908e6245cae182768003011433b800500ca014c12580010032010c23982831186593c0d040438032014c02285ef01de0444026401980a6011433a8065008603bc00c804c8087014c00080050496011433b806508e60a0c0214001800a092c00081aa808b0194006c01b08350016002860d008a016400680ef003601342f78111000a18340228059001a03bc00d804d0cea019400c400d80b201cc006827680b30114029c06500a501461428440808b0cf4002c005035601cc022805900d203bc99781fe808b0194028400580f201940d58045000a01cc0d280b50176061407d80f9014a023c1ac873301b501e6032818501f24d6c07d81ab01760ea433c81b10076119c03f4065891e019409e82af0192149a032c0850356034442e837700ce0c2433c8643009a019409e828f00e6140c03d8079129e4e9497681a70192353c44892c70a5a2884069803f09e610f412886a90642025c24989150aaa0e8431f86ef0f5a331440f84112869025e858909d08224242042c0670dee087a03cc0670e6607944a4406780e607dc073406584b601ea02ec04d00ba434405c90e280bb0d5c06290d6803706ec850805d085a421404d805d0862021407790b30b92006c02d8ed28037017404e80930862026c033808501de030c03980cf03b2019400d90b30116113422980791d823ae4774817729c23b740cf9271014101e623f816d009a01e40c190ba810b017403381d9012601cc04b80f680cf026c02e842d086202747ac80af01de030c8508ea9216608b44a28067210a172402f84a91f1202149bd86630f1a206c09889390cb2197c82782890419019e33f8159030e02fc22a8067223502fe75784531d6902be7ac809b00ba0764218809d0186084405790a1017e3b4c23f8fb1100e431205fc0bf1da611fc026804f06163ec40d98a47157a066c0ac40af80ba027421881d901363d640618211017e4d5c05740bf81b203ac23f80bf03663ec2075cfeb02e243a206ccedd02e23b0205fc04d148e0c0455e40af9eb202cc26890c4813701742139092810b01e4254406788e6061c2a784a908b2455a02ec07304c9016e02d805c80c7018c137405d88fe0daa025c08501f500d605d839e8017002c3c38355006900fe14f9444807b41a483380f50446054201cc0c906262852018ced921d6434c0b690dc803b05740184019870a017200bc6b121b5000e05f8981003a10b401f8017000612c40a791e10235000e00e83e5000603240aa40038446007405f898100e6006401e81610762000c2168039127d000e001804b23764c9a01ec067003a10b400b803c80cf00741f281a70bc2058c90c844703e900f62e080b2803b005c1118073007200f421980670192353cb5c819f01ee0d6400e83ab0ad254aa033c223007a02fc4c0809307620aec03380212d71019e11180730072019c23480999a9e0d6a033c0c90432069c239894503ba148c37b81b8807b088c00b80510073112c01c803d00ce0a9c2de85df0762159a033c1a701de11cc4a2852301e606e433b860c8073069c2d7894b08e603bc01c8067054e026494b81b8813317fc0a14039807203cc04c403d83fa050a00bc0170446026c42e4017802e03244a28205084e03ea00bc223002e00f4001833d015e483c03981ab008a02ec0fb84d9051e411404783590e6603aa01ec069007a026200bc33d01b206ac26c8e2d25a6088c00b81f7241e11a41ac835b043a1ccc1be828f01d7016406dc2ef00de124206cd20f26ee389405dc0170a0502be111809b241e069c03981ab1056)) (q (ReplayFast.packedGroup 6 0x5bc725401980024d3c0164017801a03e40728019050a005a00cc0050026003407c80730d5e006442e8006802f0014009800d01f601cc45c8683002e0d72002c013001a03e407280fb000201cc002802306b6083cb0288b904d200cc23180a30d8616bc31d802708da192a019c07300460d6c00280012a3e084a011c00d01f2039414240058046004c00680f901ca03ec000807303b200940178033000a00043028243008100ce00680f901ca00b4000402f801a03e40728001009600b61428028804b0ec4904920b04e20dfc4664023801a03ec07c800f00260ec41868042802701cc009800d01f203940118049003d008e03982850f0d007e03981a5001a00540048001002e07640b0817a802f006400f40138026003407c8009000201cc026860506b2073442e8007035a08ac059816112461b14090800b08fa005a009c00d01f2039407d800100e6008c33c867d0026001c06182bc8027012c07d884301f20054004800100e6079c02881d903e206c404680b3268216249ac801305c214b418184b502123bca011c00104fa00240398161034a003400a86f7010605bc7ac401d800204fc24b400d801a1bdc00d400d800200342148022801b00040458015003a0094904802d035a067c139800d03c500b600e8001084e084a013c23d00010096000801d084e03fa00ec00104fa01cc01281a50002022c04e8077035a09cc00e40258002008e045809d002a01cc0d6827300221a0c1ad80ef00b9008604a8188802b00b4012802300023e8c706808b002a02049a48429206a3e7c7d380b1054e12a40778e94802b3e947d080211e5a017c0118e0d1f46009400a80090002030c14684311f3e3e9c01382f10262013c9bd847f0075009e7d080270002008c70684311f4e172400d81b103e20084796805f1a3a3e8c0168289004a00541068f99005e03dc75e884302da016c296866301621134816928b24dd00be00080231c1a10c47d38015051a3e7c7d1802d01de0a7c74a80b10951009e00080231c1a10c47d38015051a3e7c7d187530eae47f43cf8f890d5600ea010cfa10002008c70680930116027400d8d1d1f4600b41448025002a002403993c102c2057c77a82f107620aec010802700663e940f881b1051a10c40388f9f1f4e0b3c42185c9089a03dc14892530cc602c43c68d330cbe3e649308206805b0054000802d0036011433b809d0b5e4c7c039808b1d3a00bc0128009006a4f040b0815f05760c5c1b880c6806b01cc00a8001005a006c0228677034a10a404e85af263e10c401a802f004a063c0564045800200b4022842d1f49011602280530015011600a802d006a02c4000809d005e022c012800900e60114077898b013e01549a4920b0636073202ac073001200b402280ef06620004049801b086606c48d74045808a005401680350162000404e802f01ee538411980530aca01345894053800200b404e802f01160094213920b0415011600a802d1f5600d600d86730cb900be000807306b600bc016c0231c19009613e80008047000413e804500ee03e44918035002a008c0cf8281019a02a40594023808a01dc00a8025004600b407c800901f60294076804101f628fc2d788430c2a0152020c3b10b5e47a41528269019218ea016c07701f2002407d80a501da0ec400a8025008a00d400080730c0a19c415280050d5d008e00a807701f2009402280fb1246002c01a800100e6008c0618a3f00a60104302867129c207347cf812101ea3ed4016897e8083005403b80f9008a248c00585af006a015c2c386150082182202bc04500ee00542d780fb1086015631b824d0c71014e0398049850a0d52011c077004603ea022c07701f600540f08025006a01dc07d80f9014a0054004800103b228fc031818501da482c02283b1063e0dfc56c404580ee03e407d8015147e018c00081d9030a482c7d780252cea116c14280a2807f0ec445e402580ee03ec00a8001004a00fc0ec8a3f01b900fe07d8001037e0c8c2f493490b72097a012c035002a01cc2ef8025034a00fc0dd94e706dd00fe0398025034a00542d7807701f603e40528009007e00d40008a3f084a4a6c98b800b00833e7c0908223005a25fc79881731f6900962ef80150b5e0e0c03b80fb01f202940049445053a0a6401f806d006a000402686770376030c212800b008a010401281a3020d011603b82d508fa174201ac07701f603e4052801500120004039800f29d600d40ec80c3147e05840228333061a4d241078185269e19dc133404580ee005407d80c901f600d451f800103b203e4052800929d6003c022819908a20612022c00900e605841d88043854a0dd40634035800209f407c80fb00d6008e0008a3f0c9500567d28001006a00540a680231c1a3e9c21684271f3e3e84254816d00773a540778ebc8047000400584271c25005601a814d000201dc0ec80150dd600d403b80f901f602940048045007e59d4321800103b201343628faf1176116c1c684870642218a00ac03501f203ec0528009008a00fcb3a803b26e20004011802903b2010c33f81f10362012400a80e525ea4d4c25a96971215012600082b5001200fc06980ed088a0a8429a9567063d011607d8001018600d401d802301f200a40ec83b50cf201140368284808b0024b3a8043010e3cb2021c0d50565) (q (ReplayFast.packedGroup 5 0xe00280010016000c142808b01f2039432e40038006002c00082c10052084a001c00b000a00040d6822b033e0024039802b019233c46a780fb01ee0f0c0ed81270036206c01c800d23d62264b0e803f00060d640e682cd20e1003600080290441002e00a8001001603246a780108017000433181ad04560014010801500e6002c3398675001a0274045827300220d6c241802901de00c2006c005000206b4115802101f206fc0c280e100520fbc142857d0afe0394330400b800a00040d6822b0042006c0058005003603e400481bb000206b41158021016600543388029050a039403592f526a603a400c84d10395002e025867e800b003c00680f901f60294004800501da01bc00581bf0002012c01480c3076a19e400a80c9037a0452007c00d01f203ec0528009000a03b4037800b037e0004025802901860ed433c94eb288a0054483800f05b6067c0648253037a293c1e387b4801f01d40b780608017003407c80fb014a002400280ed00e6002c1408006801700040098605001a03ec007819f00e60d641ad85f9009a03e40528009000a03b403794eb288a00540d6822b0166005c185800b003a3d4c0b784d11d25007600c8f728017003407c80fb014a002400280ed00de002ca75801508fa3d3400cc16f1c6d005e13586c11215004e0048005002a01cc1ec819f06be003407c80fb014a002400294eb002a02f431e8e8d02de3df2007c00d01f203ec0528009000a53ac00a800100e6003c30281a507b20482007c00d01f203ec0528009000a53ac00a807310ba001c09083d9001a03e407d80a500120014a758073288a21740038121001e0de41b880132cce03b4037800b000201341db847d0636141c0ec937d033e54da007c00d01f203ec0528009000a03b4037800b29d6511400a8073001e217400980072b2e048400b804d039a11f40134017801a03e407d80a500120014a758073001e51140099597039a007a009c00d01f203ec0528009000a53ac076807310ba001c4688318801f0004302800d01f203ec0528009000a53ac03981a502420f6400a4005801a03ec07c8009000201cc07280130762001400b81d90032003c2c5815f0576101c017801d006e17f410796051172093c1ba813729a2160c174401d802e004c1d880050002076400c8073001a03e4072800902be0aec203802f050a01cc00983b10032000400b81d9001a03e4072800902be0aec02380c3090600a400284250b5e007407a803d009a4c5a00ec01d0cee032a00cc001002e030c0ec800500260ec400680f901ca00543578025024222e4152800b005e086400c804d08fa008c24180279eb6) (ReplayFast.packedGroup 0 0x8073000a000c0d28007018606ec33980c90441)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32113 : (runProg 6 (evenMask 217) (s32113,get4 s32113 0) p32113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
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
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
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
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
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
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h60 h62 h63 h64 h72 h78 h80 h88 h96 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s32113 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R (R Z7487 u64 64) u80 80),(R u1 Z3 1)⟩,⟨Z934,Z4996,Z934,Z934⟩,⟨(R Z1813 u103 103),Z5638,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2667,(R Z6771 u104 104),Z2667,Z2667⟩⟩,⟨⟨Z165,Z4219,(R (R Z7649 u24 24) u88 88),Z165⟩,⟨(R Z1143 u88 88),Z5243,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1987,Z5774,Z1987,Z1987⟩,⟨(R u49 Z2895 49),(R (R Z6862 u64 64) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4442 u106 106),Z7738,(R u1 Z420 1)⟩,⟨Z1381,Z5376,Z1381,Z1381⟩,⟨(R (R Z2291 u106 106) u124 124),Z6224,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3317,(R (R Z7201 u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z591 u44 44),(R Z4652 u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1495 93),Z5515,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),Z6524,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3615,(R Z7396 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,Z7512,(R u65 Z31 65)⟩,⟨Z988,(R Z5021 u103 103),Z988,Z988⟩,⟨Z1847,(R Z5672 u103 103),Z1847,Z1847⟩,⟨Z2738,(R (R Z6794 u24 24) u88 88),Z2738,Z2738⟩⟩,⟨⟨Z191,(R Z4272 u96 96),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),Z191⟩,⟨Z1194,Z5268,Z1194,Z1194⟩,⟨(R Z2052 u8 8),(R Z5828 u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z6973 u24 24) u88 88),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z497 78),(R Z4513 u96 96),Z7764,(R u78 Z497 78)⟩,⟨Z1413,(R Z5420 u96 96),Z1413,Z1413⟩,⟨(R u109 Z2318 109),(R Z6309 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,(R Z7257 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4931,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1556 29),(R Z5538 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),(R Z6573 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3651,(R (R (R Z7425 u24 24) u80 80) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4078 u96 96),(R (R (R Z7570 u24 24) u88 88) u104 104),(R u65 Z66 65)⟩,⟨Z1023,(R Z5197 u96 96),Z1023,Z1023⟩,⟨(R u45 Z1879 45),(R (R Z5709 u96 96) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2786 u126 126),(R (R Z6825 u24 24) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z4327 u96 96),(R (R Z7685 u24 24) u88 88),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1316,(R Z5293 u106 106),Z1316,Z1316⟩,⟨(R Z2159 u44 44),(R Z6001 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7081 u64 64) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z541,(R Z4536 u96 96),(R Z7795 u64 64),Z541⟩,⟨Z1430,Z5448,Z1430,Z1430⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6388,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3465,Z7311,Z3465,Z3465⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4954,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z5567 u106 106),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2558 113),(R Z6632 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3716,(R Z7441 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4102,(R Z7612 u44 44),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),Z5218,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1949,(R (R Z5734 u96 96) u106 106),Z1949,Z1949⟩,⟨(R (R Z2839 u103 103) u127 127),Z6843,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u72 Z329 72),Z4382,(R Z7707 u104 104),(R u72 Z329 72)⟩,⟨Z1350,Z5347,Z1350,Z1350⟩,⟨Z2223,Z6092,Z2223,Z2223⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7147 u104 104),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z561,Z4598,(R Z7820 u44 44),Z561⟩,⟨(R u29 Z1470 29),Z5475,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6460 u24 24) u88 88),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3531,Z7348,Z3531,Z3531⟩⟩,⟨⟨Z894,Z4973,Z894,Z894⟩,⟨Z1736,(R Z5604 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2612 113),(R Z6708 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3765,(R (R (R Z7461 u44 44) u80 80) u104 104),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,Z7496,(R u65 Z19 65)⟩,⟨Z959,(R Z5003 u96 96),Z959,Z959⟩,⟨Z1818,(R Z5654 u96 96),Z1818,Z1818⟩,⟨(R Z2676 u124 124),Z6776,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u72 Z173 72),(R Z4227 u106 106),(R (R (R Z7653 u24 24) u44 44) u88 88),(R u72 Z173 72)⟩,⟨Z1148,(R Z5250 u103 103),Z1148,Z1148⟩,⟨Z1999,(R Z5791 u103 103),Z1999,Z1999⟩,⟨(R u113 Z2933 113),Z6869,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4448,(R Z7742 u104 104),(R u65 Z441 65)⟩,⟨Z1385,Z5385,Z1385,Z1385⟩,⟨(R u45 Z2297 45),(R (R Z6248 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3327,(R (R Z7228 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z599,Z4693,Z599,Z599⟩,⟨(R u29 Z1501 29),Z5523,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),Z6536,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3619,(R Z7401 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4055,Z7522,(R u1 Z37 1)⟩,⟨Z993,Z5025,Z993,Z993⟩,⟨Z1854,Z5676,Z1854,Z1854⟩,⟨Z2750,Z6803,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z4280,(R (R (R Z7671 u24 24) u44 44) u88 88),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),Z5272,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2083,Z5942,Z2083,Z2083⟩,⟨Z2999,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z512,(R Z4518 u96 96),(R Z7770 u104 104),Z512⟩,⟨(R u60 Z1417 60),Z5426,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2323 109),(R (R Z6320 u80 80) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3386,(R Z7286 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4939,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5545,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2530 49),Z6588,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3677,(R (R (R Z7429 u24 24) u80 80) u88 88),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R (R Z7574 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1030,(R Z5201 u106 106),Z1030,Z1030⟩,⟨(R u109 Z1906 109),(R Z5713 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2797,Z6829,Z2797,Z2797⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z4335,(R Z7689 u104 104),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1327,Z5303,Z1327,Z1327⟩,⟨Z2189,Z6016,Z2189,Z2189⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7107 u24 24) u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z545,(R Z4560 u103 103),(R (R Z7799 u44 44) u104 104),Z545⟩,⟨Z1441,(R Z5455 u96 96),Z1441,Z1441⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6408,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3489,(R (R Z7332 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z784,(R Z4958 u103 103),Z784,Z784⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5587 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6648 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3733,(R (R Z7446 u44 44) u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4190,(R (R (R Z7635 u24 24) u88 88) u104 104),(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),(R Z5227 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1967,(R Z5753 u103 103),Z1967,Z1967⟩,⟨Z2846,(R Z6848 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z340,Z4400,(R (R Z7711 u64 64) u104 104),Z340⟩,⟨Z1356,Z5357,Z1356,Z1356⟩,⟨Z2236,Z6136,Z2236,Z2236⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7166 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z566,Z4603,(R (R Z7831 u44 44) u64 64),Z566⟩,⟨(R u29 Z1475 29),(R Z5482 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R Z6476 u24 24) u88 88),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3563,(R Z7354 u104 104),Z3563,Z3563⟩⟩,⟨⟨Z906,Z4981,Z906,Z906⟩,⟨(R Z1760 u106 106),Z5612,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2616 113),Z6753,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3793,(R (R Z7465 u80 80) u104 104),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R (R (R Z7504 u24 24) u88 88) u104 104),(R u65 Z23 65)⟩,⟨Z969,(R Z5007 u96 96),Z969,Z969⟩,⟨Z1824,(R Z5658 u96 96),Z1824,Z1824⟩,⟨(R u49 Z2682 49),(R Z6783 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z179 72),Z4234,(R (R Z7657 u24 24) u88 88),(R u72 Z179 72)⟩,⟨(R Z1169 u24 24),Z5254,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2033,(R Z5798 u106 106),Z2033,Z2033⟩,⟨(R u62 Z2953 62),(R Z6877 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z469,(R Z4470 u96 96),(R Z7748 u44 44),Z469⟩,⟨Z1396,(R Z5392 u103 103),Z1396,Z1396⟩,⟨(R u45 Z2303 45),Z6280,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3335,(R (R Z7233 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z606,Z4923,Z606,Z606⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5527,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2516 113),Z6548,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3635,(R Z7407 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4062,(R Z7532 u44 44),(R u1 Z42 1)⟩,⟨Z1003,(R Z5032 u103 103),Z1003,Z1003⟩,⟨Z1864,(R Z5683 u103 103),Z1864,Z1864⟩,⟨Z2772,Z6813,Z2772,Z2772⟩⟩,⟨⟨Z257,(R Z4288 u106 106),(R (R Z7675 u24 24) u88 88),Z257⟩,⟨(R u29 Z1255 29),Z5279,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),(R (R Z5981 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7004,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z522,(R (R Z4526 u96 96) u106 106),(R (R Z7775 u64 64) u104 104),Z522⟩,⟨(R u60 Z1422 60),(R Z5435 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2330 45),(R Z6333 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3427,(R Z7298 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z724,Z4943,Z724,Z724⟩,⟨(R u93 Z1590 93),(R Z5552 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),(R (R Z6604 u44 44) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3690,(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4091 u103 103),Z7579,(R u1 Z90 1)⟩,⟨(R Z1037 u88 88),Z5210,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1930,(R Z5720 u96 96),Z1930,Z1930⟩,⟨(R u63 Z2807 63),Z6833,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u78 Z293 78),Z4346,(R Z7697 u104 104),(R u78 Z293 78)⟩,⟨Z1333,Z5322,Z1333,Z1333⟩,⟨Z2209,(R Z6028 u64 64),Z2209,Z2209⟩,⟨(R u60 Z3061 60),(R (R Z7116 u24 24) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z550,Z4570,(R Z7805 u104 104),Z550⟩,⟨(R Z1460 u96 96),(R Z5459 u96 96),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u45 Z2395 45),Z6428,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3498,(R (R (R Z7336 u24 24) u44 44) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4962,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5593,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),Z6664,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3741,(R Z7450 u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4202,(R (R Z7640 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R Z1117 u24 24),Z5231,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1972 u104 104),Z5757,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2867,Z6853,Z2867,Z2867⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4427 u96 96),(R Z7716 u44 44),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1360,(R (R Z5365 u96 96) u103 103),Z1360,Z1360⟩,⟨Z2240,Z6184,Z2240,Z2240⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7184,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z571,(R (R Z4623 u103 103) u106 106),(R Z7839 u64 64),Z571⟩,⟨(R u93 Z1484 93),(R Z5490 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2484 u80 80),(R (R Z6488 u24 24) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3572,Z7365,Z3572,Z3572⟩⟩,⟨⟨Z923,Z4985,Z923,Z923⟩,⟨Z1765,Z5620,Z1765,Z1765⟩,⟨(R u60 Z2645 60),(R Z6757 u44 44),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3806,(R (R Z7471 u44 44) u80 80),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R (R Z7508 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z980,(R Z5014 u106 106),Z980,Z980⟩,⟨Z1831,(R Z5665 u106 106),Z1831,Z1831⟩,⟨(R u113 Z2719 113),(R Z6788 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z184 72),Z4258,(R (R (R Z7662 u24 24) u88 88) u104 104),(R u72 Z184 72)⟩,⟨Z1186,(R (R Z5261 u96 96) u106 106),Z1186,Z1186⟩,⟨Z2041,(R (R Z5817 u103 103) u106 106),Z2041,Z2041⟩,⟨(R u60 Z2962 60),(R (R Z6945 u64 64) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4487 u106 106),Z7756,(R u78 Z486 78)⟩,⟨Z1409,Z5403,Z1409,Z1409⟩,⟨(R u109 Z2313 109),(R Z6300 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,Z7243,Z3352,Z3352⟩⟩,⟨⟨(R Z613 u80 80),Z4927,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5534 u96 96) u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2521 113),Z6564,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3642,(R (R (R Z7411 u24 24) u80 80) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4070,Z7552,(R u65 Z62 65)⟩,⟨(R Z1010 u24 24),Z5042,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1869 u104 104),Z5693,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2782 u126 126),(R (R (R Z6821 u24 24) u88 88) u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u72 Z276 72),Z4315,(R (R Z7680 u24 24) u88 88),(R u72 Z276 72)⟩,⟨(R u93 Z1287 93),(R Z5286 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2145,Z5992,Z2145,Z2145⟩,⟨(R u63 Z3012 63),(R Z7052 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z535,(R Z4531 u96 96),Z7784,Z535⟩,⟨(R u60 Z1426 60),Z5439,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6348 u64 64) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3437,(R Z7304 u80 80),Z3437,Z3437⟩⟩,⟨⟨Z750,Z4947,Z750,Z750⟩,⟨(R Z1627 u24 24),(R (R Z5559 u103 103) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2554 113),(R Z6616 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3708,(R (R Z7437 u44 44) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4098,(R (R Z7605 u44 44) u104 104),(R u1 Z100 1)⟩,⟨(R Z1041 u88 88),(R Z5214 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1943,(R (R Z5727 u96 96) u103 103),Z1943,Z1943⟩,⟨(R Z2835 u127 127),Z6839,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z320,Z4352,Z7702,Z320⟩,⟨Z1344,(R Z5341 u96 96),Z1344,Z1344⟩,⟨Z2217,(R (R Z6056 u24 24) u88 88),Z2217,Z2217⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7121 u44 44),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z556,(R Z4591 u103 103),(R Z7813 u104 104),Z556⟩,⟨(R (R Z1464 u96 96) u124 124),Z5467,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u109 Z2409 109),Z6444,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3506,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4969,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1729,(R (R Z5600 u96 96) u103 103),Z1729,Z1729⟩,⟨(R u113 Z2602 113),Z6692,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3760,(R (R Z7454 u44 44) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z161,(R Z4210 u96 96),(R (R (R Z7645 u24 24) u44 44) u88 88),Z161⟩,⟨Z1128,(R Z5239 u103 103),Z1128,Z1128⟩,⟨Z1978,(R Z5764 u103 103),Z1978,Z1978⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6857 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z4434,(R Z7733 u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1370,(R Z5369 u96 96),Z1370,Z1370⟩,⟨Z2277,(R Z6204 u104 104),Z2277,Z2277⟩,⟨(R (R (R (R Z3313 u96 96) u124 124) u126 126) u127 127),(R Z7193 u80 80),(R (R (R (R Z3313 u96 96) u124 124) u126 126) u127 127),(R (R (R (R Z3313 u96 96) u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z579,(R Z4632 u103 103),(R Z7851 u64 64),Z579⟩,⟨(R u93 Z1489 93),Z5509,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),(R Z6504 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3594,(R Z7379 u44 44),Z3594,Z3594⟩⟩,⟨⟨Z930,Z4992,Z930,Z930⟩,⟨Z1789,(R Z5627 u103 103),Z1789,Z1789⟩,⟨Z2660,(R (R Z6767 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3829,(R Z7479 u80 80),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R (R Z7488 u64 64) u80 80),(R u1 Z8 1)⟩,⟨Z936,Z4997,Z936,Z936⟩,⟨(R Z1814 u103 103),Z5639,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2670,Z6773,Z2670,Z2670⟩⟩,⟨⟨(R Z166 u8 8),Z4220,(R (R Z7650 u24 24) u88 88),(R Z166 u8 8)⟩,⟨(R Z1144 u88 88),(R Z5247 u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1989,Z5775,Z1989,Z1989⟩,⟨(R u113 Z2921 113),(R Z6863 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4443 u106 106),Z7739,(R u1 Z421 1)⟩,⟨Z1382,Z5377,Z1382,Z1382⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6232 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3318,(R (R Z7203 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z593,(R Z4655 u106 106),Z593,Z593⟩,⟨(R u93 Z1497 93),Z5516,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2509 113),Z6528,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3616,(R Z7397 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,Z7513,(R u65 Z32 65)⟩,⟨Z989,(R Z5022 u106 106),Z989,Z989⟩,⟨Z1848,(R Z5673 u106 106),Z1848,Z1848⟩,⟨(R u62 Z2745 62),Z6797,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z218,Z4274,(R (R (R Z7667 u24 24) u44 44) u88 88),Z218⟩,⟨(R Z1195 u88 88),(R Z5269 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2053 u8 8),(R Z5839 u106 106),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z6974 u24 24) u88 88) u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z499,(R Z4515 u96 96),(R Z7767 u64 64),Z499⟩,⟨Z1414,Z5422,Z1414,Z1414⟩,⟨(R u109 Z2319 109),(R Z6312 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3370,(R Z7267 u104 104),Z3370,Z3370⟩⟩,⟨⟨(R u78 Z714 78),Z4932,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5542,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2526 49),(R Z6576 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3672,(R (R (R (R Z7426 u24 24) u80 80) u88 88) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4080 u96 96),(R (R (R Z7571 u24 24) u44 44) u88 88),(R u65 Z67 65)⟩,⟨Z1024,Z5198,Z1024,Z1024⟩,⟨(R u45 Z1880 45),(R (R Z5710 u96 96) u106 106),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2787,(R (R Z6826 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z285 72),(R Z4328 u96 96),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u72 Z285 72)⟩,⟨Z1321,(R Z5294 u106 106),Z1321,Z1321⟩,⟨(R Z2160 u44 44),(R Z6004 u44 44),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7083 u24 24) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z542,(R Z4540 u96 96),(R Z7796 u64 64),Z542⟩,⟨(R u60 Z1431 60),Z5449,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2382,Z6392,Z2382,Z2382⟩,⟨Z3471,Z7317,Z3471,Z3471⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4955 u96 96),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z5568 u106 106),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨Z2575,(R Z6636 u44 44),Z2575,Z2575⟩,⟨Z3718,(R (R Z7443 u64 64) u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4103,Z7618,(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),Z5222,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,(R Z5738 u96 96),Z1956,Z1956⟩,⟨Z2840,Z6845,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z331 72),Z4384,(R Z7708 u104 104),(R u72 Z331 72)⟩,⟨Z1353,(R Z5352 u96 96),Z1353,Z1353⟩,⟨Z2224,Z6096,Z2224,Z2224⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7148 u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z562,Z4599,(R Z7821 u44 44),Z562⟩,⟨(R u29 Z1471 29),Z5476,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R (R Z6464 u24 24) u88 88) u104 104),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3533,Z7349,Z3533,Z3533⟩⟩,⟨⟨Z900,Z4974,Z900,Z900⟩,⟨Z1737,(R Z5609 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2613 113),(R Z6712 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3767,(R (R Z7462 u80 80) u104 104),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R (R Z7501 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z960,(R (R Z5004 u96 96) u103 103),Z960,Z960⟩,⟨Z1819,(R (R Z5655 u96 96) u103 103),Z1819,Z1819⟩,⟨(R Z2678 u124 124),Z6777,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4228 u106 106),(R (R Z7654 u24 24) u88 88),(R u72 Z174 72)⟩,⟨Z1160,(R Z5251 u106 106),Z1160,Z1160⟩,⟨Z2001,(R Z5792 u103 103),Z2001,Z2001⟩,⟨(R u113 Z2934 113),(R Z6873 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4450,(R Z7743 u104 104),(R u65 Z447 65)⟩,⟨Z1393,Z5386,Z1393,Z1393⟩,⟨(R u45 Z2298 45),Z6252,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3328,(R (R Z7229 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z600,Z4694,Z600,Z600⟩,⟨(R u29 Z1502 29),(R Z5524 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),(R Z6540 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3620,(R Z7402 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4056,(R Z7524 u44 44),(R u1 Z38 1)⟩,⟨Z997,(R (R Z5029 u103 103) u106 106),Z997,Z997⟩,⟨Z1858,(R (R Z5680 u103 103) u106 106),Z1858,Z1858⟩,⟨(R u62 Z2754 62),(R (R Z6806 u24 24) u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4282 u103 103),(R (R (R (R Z7672 u24 24) u44 44) u64 64) u88 88),(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),Z5273,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),Z5964,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6989,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z517,(R Z4519 u96 96),(R Z7771 u104 104),Z517⟩,⟨Z1418,(R Z5432 u96 96),Z1418,Z1418⟩,⟨(R u109 Z2325 109),(R (R Z6321 u44 44) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3413,(R Z7291 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4940,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1567 29),Z5546,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),Z6592,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3680,(R (R (R Z7430 u24 24) u80 80) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4086,(R (R Z7575 u24 24) u88 88),(R u65 Z71 65)⟩,⟨Z1031,Z5202,Z1031,Z1031⟩,⟨(R Z1920 u103 103),(R (R Z5717 u96 96) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2801 63),Z6830,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u72 Z289 72),Z4336,Z7691,(R u72 Z289 72)⟩,⟨Z1329,(R Z5316 u96 96),Z1329,Z1329⟩,⟨Z2203,Z6017,Z2203,Z2203⟩,⟨(R Z3051 u127 127),(R (R Z7109 u24 24) u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z546,(R Z4563 u106 106),(R (R Z7800 u44 44) u104 104),Z546⟩,⟨Z1442,(R (R Z5456 u96 96) u103 103),Z1442,Z1442⟩,⟨(R u45 Z2386 45),Z6412,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3493,(R (R Z7333 u24 24) u88 88),Z3493,Z3493⟩⟩,⟨⟨Z787,(R Z4959 u106 106),Z787,Z787⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5588,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z6652 u44 44) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3735,(R Z7447 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4192,(R (R Z7637 u24 24) u88 88),(R u65 Z125 65)⟩,⟨Z1091,(R Z5228 u106 106),Z1091,Z1091⟩,⟨Z1968,(R Z5754 u106 106),Z1968,Z1968⟩,⟨Z2852,(R Z6849 u44 44),Z2852,Z2852⟩⟩,⟨⟨Z343,Z4403,(R Z7712 u44 44),Z343⟩,⟨Z1357,Z5358,Z1357,Z1357⟩,⟨Z2237,(R Z6140 u104 104),Z2237,Z2237⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7177,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z567,Z4604,(R (R Z7832 u44 44) u64 64),Z567⟩,⟨(R u29 Z1477 29),(R Z5483 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2467,(R (R Z6480 u24 24) u88 88),Z2467,Z2467⟩,⟨Z3564,Z7356,Z3564,Z3564⟩⟩,⟨⟨Z907,Z4982,Z907,Z907⟩,⟨Z1761,(R Z5617 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2617 113),Z6754,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3794,(R (R (R Z7467 u64 64) u80 80) u104 104),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R (R (R Z7505 u24 24) u44 44) u88 88),(R u65 Z24 65)⟩,⟨Z970,(R Z5008 u96 96),Z970,Z970⟩,⟨Z1825,(R Z5659 u96 96),Z1825,Z1825⟩,⟨(R Z2705 u61 61),(R (R Z6785 u80 80) u104 104),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u72 Z180 72),Z4235,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u72 Z180 72)⟩,⟨(R Z1170 u24 24),(R Z5258 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2035,Z5802,Z2035,Z2035⟩,⟨(R u62 (R u60 Z2957 60) 62),Z6879,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z475,Z4476,(R Z7749 u44 44),Z475⟩,⟨Z1406,(R Z5393 u103 103),Z1406,Z1406⟩,⟨(R u45 Z2305 45),Z6284,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3339,(R (R Z7234 u24 24) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z607,Z4924,Z607,Z607⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5528,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2517 113),Z6552,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3637,(R Z7408 u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4063,Z7533,(R u1 Z43 1)⟩,⟨Z1004,(R Z5036 u106 106),Z1004,Z1004⟩,⟨(R Z1865 u104 104),(R Z5687 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2773,(R (R Z6818 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z266,Z4290,(R (R (R Z7677 u24 24) u64 64) u88 88),Z266⟩,⟨(R u29 Z1261 29),Z5280,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2128 109),(R (R Z5984 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7019 u44 44),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z530,(R (R Z4527 u96 96) u106 106),(R Z7776 u44 44),Z530⟩,⟨(R u60 Z1423 60),(R Z5436 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2331 45),(R Z6336 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3428,(R (R Z7300 u44 44) u80 80),Z3428,Z3428⟩⟩,⟨⟨Z729,(R Z4944 u103 103),Z729,Z729⟩,⟨(R u93 Z1591 93),Z5553,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2551 113),(R Z6608 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3691,(R Z7434 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4092 u103 103),(R Z7580 u104 104),(R u1 Z91 1)⟩,⟨(R Z1038 u88 88),(R Z5211 u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1936,(R Z5721 u96 96),Z1936,Z1936⟩,⟨Z2817,Z6834,Z2817,Z2817⟩⟩,⟨⟨Z300,Z4347,(R Z7698 u44 44),Z300⟩,⟨Z1335,Z5323,Z1335,Z1335⟩,⟨(R Z2210 u44 44),Z6036,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3067 60),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z551,Z4572,(R (R Z7807 u64 64) u104 104),Z551⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z5460 u96 96),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6432,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3500,(R (R Z7339 u24 24) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4966,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5594,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),Z6668,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3756,(R Z7451 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4203,(R (R (R Z7642 u24 24) u64 64) u88 88),(R u65 Z129 65)⟩,⟨(R Z1119 u24 24),(R Z5236 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1973 u104 104),(R (R Z5761 u103 103) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2868,Z6854,Z2868,Z2868⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R Z4428 u96 96),Z7720,(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1362,(R (R Z5366 u96 96) u106 106),Z1362,Z1362⟩,⟨Z2241,(R (R Z6188 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7185,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z573,(R (R Z4624 u103 103) u106 106),(R Z7841 u64 64),Z573⟩,⟨(R u93 Z1485 93),Z5494,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z6492 u24 24) u64 64) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3575,Z7366,Z3575,Z3575⟩⟩,⟨⟨Z924,Z4986,Z924,Z924⟩,⟨Z1770,Z5621,Z1770,Z1770⟩,⟨(R u60 Z2646 60),Z6759,(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3823,(R (R Z7472 u44 44) u80 80),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R (R Z7509 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z983,Z5015,Z983,Z983⟩,⟨Z1834,Z5666,Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R Z6789 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z185 72),Z4262,(R (R (R Z7663 u24 24) u88 88) u104 104),(R u72 Z185 72)⟩,⟨Z1190,(R Z5262 u96 96),Z1190,Z1190⟩,⟨Z2042,(R (R Z5818 u103 103) u106 106),Z2042,Z2042⟩,⟨(R u62 Z2965 62),(R (R Z6947 u24 24) u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z488,Z4492,(R Z7758 u64 64),Z488⟩,⟨Z1410,Z5404,Z1410,Z1410⟩,⟨(R u109 Z2314 109),(R (R (R Z6301 u24 24) u80 80) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3353,Z7248,Z3353,Z3353⟩⟩,⟨⟨(R Z616 u80 80),Z4928,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1553,(R (R Z5535 u96 96) u106 106),Z1553,Z1553⟩,⟨Z2522,(R Z6565 u64 64),Z2522,Z2522⟩,⟨Z3644,(R (R Z7422 u64 64) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4071,(R (R Z7567 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R Z1014 u24 24),Z5043,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1870 u104 104),Z5694,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2783,(R (R (R Z6822 u24 24) u44 44) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z277 72),Z4318,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u72 Z277 72)⟩,⟨(R u93 Z1292 93),(R Z5287 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z5993,Z2156,Z2156⟩,⟨(R u63 Z3018 63),(R Z7060 u104 104),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z536,(R Z4532 u96 96),(R Z7786 u64 64),Z536⟩,⟨Z1427,(R Z5443 u96 96),Z1427,Z1427⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6356 u24 24) u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3460,(R (R Z7306 u64 64) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z767,Z4948,Z767,Z767⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5560 u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2555 113),(R Z6620 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3710,(R Z7438 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4099,(R Z7607 u104 104),(R u1 Z101 1)⟩,⟨Z1042,(R Z5215 u106 106),Z1042,Z1042⟩,⟨Z1945,(R (R Z5728 u96 96) u103 103),Z1945,Z1945⟩,⟨(R Z2836 u103 103),(R Z6840 u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z321 u8 8),Z4354,Z7703,(R Z321 u8 8)⟩,⟨Z1347,Z5342,Z1347,Z1347⟩,⟨Z2219,Z6060,Z2219,Z2219⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7124,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z557,(R Z4592 u103 103),(R (R Z7814 u64 64) u104 104),Z557⟩,⟨(R (R Z1465 u96 96) u124 124),Z5468,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u109 Z2412 109),(R Z6448 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3510,Z7344,Z3510,Z3510⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4970,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1730,(R (R Z5601 u96 96) u106 106),Z1730,Z1730⟩,⟨(R u113 Z2603 113),Z6696,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3762,(R Z7455 u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4211 u96 96),(R (R Z7646 u24 24) u88 88),(R Z162 u8 8)⟩,⟨Z1139,(R Z5240 u106 106),Z1139,Z1139⟩,⟨Z1982,(R Z5768 u106 106),Z1982,Z1982⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6858 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z4435,(R Z7734 u44 44),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1374,Z5373,Z1374,Z1374⟩,⟨Z2286,Z6212,Z2286,Z2286⟩,⟨(R (R (R Z3314 u96 96) u126 126) u127 127),(R (R Z7195 u44 44) u80 80),(R (R (R Z3314 u96 96) u126 126) u127 127),(R (R (R Z3314 u96 96) u126 126) u127 127)⟩⟩,⟨⟨Z582,(R Z4636 u103 103),(R Z7852 u64 64),Z582⟩,⟨(R u93 Z1490 93),(R Z5510 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),Z6512,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3596,(R Z7381 u44 44),Z3596,Z3596⟩⟩,⟨⟨Z931,Z4993,Z931,Z931⟩,⟨Z1791,(R Z5632 u106 106),Z1791,Z1791⟩,⟨Z2661,Z6768,Z2661,Z2661⟩,⟨Z3830,(R Z7480 u80 80),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R (R Z7489 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z941,Z4998,Z941,Z941⟩,⟨Z1815,Z5643,Z1815,Z1815⟩,⟨Z2673,Z6774,Z2673,Z2673⟩⟩,⟨⟨(R Z167 u8 8),(R Z4224 u103 103),(R (R (R Z7651 u24 24) u64 64) u88 88),(R Z167 u8 8)⟩,⟨(R Z1145 u88 88),Z5248,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1996,Z5779,Z1996,Z1996⟩,⟨(R u113 Z2927 113),(R Z6864 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4444 u106 106),(R Z7740 u64 64),(R u65 Z434 65)⟩,⟨Z1383,(R Z5382 u103 103),Z1383,Z1383⟩,⟨(R Z2293 u124 124),(R Z6236 u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3323,Z7206,Z3323,Z3323⟩⟩,⟨⟨Z594,(R Z4656 u106 106),Z594,Z594⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5521 u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2510 113),(R Z6532 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3617,(R (R (R Z7399 u24 24) u80 80) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R Z7515 u44 44),(R u65 Z34 65)⟩,⟨Z991,Z5023,Z991,Z991⟩,⟨Z1852,Z5674,Z1852,Z1852⟩,⟨(R u62 Z2748 62),(R Z6799 u44 44),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u65 Z221 65),Z4277,(R (R (R Z7669 u24 24) u44 44) u88 88),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),(R Z5270 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2055 u8 8),(R Z5843 u106 106),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z6977 u24 24) u88 88),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4516 u96 96),(R Z7768 u64 64),(R u78 Z502 78)⟩,⟨Z1415,(R Z5424 u106 106),Z1415,Z1415⟩,⟨(R u109 Z2320 109),(R Z6313 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,(R Z7273 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z715 78),Z4933,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u29 Z1564 29),(R Z5543 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),Z6580,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3674,(R (R (R (R Z7427 u24 24) u44 44) u80 80) u88 88),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4081,(R (R Z7572 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z1025,Z5199,Z1025,Z1025⟩,⟨(R u45 Z1886 45),(R Z5711 u96 96),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u63 Z2795 63),(R (R Z6827 u24 24) u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u72 Z286 72),Z4332,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u72 Z286 72)⟩,⟨Z1322,Z5298,Z1322,Z1322⟩,⟨Z2161,Z6008,Z2161,Z2161⟩,⟨(R (R Z3048 u124 124) u127 127),Z7085,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z543,Z4556,(R (R Z7797 u44 44) u104 104),Z543⟩,⟨(R u60 Z1432 60),Z5450,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2383 45),(R Z6400 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3472,(R (R Z7320 u24 24) u88 88),Z3472,Z3472⟩⟩,⟨⟨(R Z776 u77 77),Z4956,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5573,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6640 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3719,(R Z7444 u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4104,(R (R Z7633 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),(R Z5224 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,(R Z5739 u96 96),Z1957,Z1957⟩,⟨Z2841,Z6846,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z332 72),Z4387,(R Z7709 u104 104),(R u72 Z332 72)⟩,⟨Z1354,Z5353,Z1354,Z1354⟩,⟨Z2225,(R Z6100 u64 64),Z2225,Z2225⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7149 u104 104),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z563,Z4600,(R Z7824 u44 44),Z563⟩,⟨(R u29 Z1473 29),Z5477,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2459 u64 64),(R (R (R Z6468 u24 24) u44 44) u88 88),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3536,Z7350,Z3536,Z3536⟩⟩,⟨⟨Z901,Z4979,Z901,Z901⟩,⟨Z1750,(R Z5610 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2614 113),Z6726,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3773,(R (R Z7463 u80 80) u104 104),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R (R Z7502 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z962,(R (R Z5005 u96 96) u106 106),Z962,Z962⟩,⟨Z1821,(R (R Z5656 u96 96) u106 106),Z1821,Z1821⟩,⟨(R Z2679 u124 124),(R (R (R Z6781 u24 24) u80 80) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z175,Z4231,(R (R Z7655 u24 24) u88 88),Z175⟩,⟨Z1161,Z5252,Z1161,Z1161⟩,⟨Z2031,(R Z5796 u106 106),Z2031,Z2031⟩,⟨Z2946,Z6874,Z2946,Z2946⟩⟩,⟨⟨(R Z455 u77 77),Z4451,(R Z7745 u104 104),(R Z455 u77 77)⟩,⟨Z1394,(R (R Z5390 u103 103) u106 106),Z1394,Z1394⟩,⟨(R u45 Z2301 45),Z6256,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3331,(R (R (R Z7230 u24 24) u88 88) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z601,Z4921,Z601,Z601⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5525 u106 106),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2514 113),(R Z6541 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3632,(R (R Z7404 u44 44) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4058,Z7525,(R u1 Z39 1)⟩,⟨Z998,(R Z5030 u103 103),Z998,Z998⟩,⟨Z1859,(R Z5681 u103 103),Z1859,Z1859⟩,⟨Z2763,Z6809,Z2763,Z2763⟩⟩,⟨⟨(R Z244 u77 77),(R Z4284 u103 103),(R (R Z7673 u24 24) u88 88),(R Z244 u77 77)⟩,⟨Z1200,(R Z5277 u103 103),Z1200,Z1200⟩,⟨(R u45 Z2089 45),(R Z5972 u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z3002 60),(R Z6991 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z518,(R Z4520 u96 96),(R Z7773 u104 104),Z518⟩,⟨Z1419,Z5433,Z1419,Z1419⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6328 u80 80),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3417,(R (R (R Z7295 u24 24) u80 80) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z4941 u96 96),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5547,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2532 49),Z6596,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3684,(R (R (R Z7431 u24 24) u80 80) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,Z4087,(R (R Z7576 u24 24) u88 88),Z88⟩,⟨Z1035,Z5203,Z1035,Z1035⟩,⟨Z1924,(R (R Z5718 u96 96) u106 106),Z1924,Z1924⟩,⟨(R u63 Z2802 63),(R Z6831 u104 104),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4339 u103 103),Z7694,(R u78 Z290 78)⟩,⟨Z1330,Z5317,Z1330,Z1330⟩,⟨Z2204,Z6020,Z2204,Z2204⟩,⟨(R u60 Z3054 60),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z547,(R Z4564 u106 106),(R (R (R Z7802 u44 44) u64 64) u104 104),Z547⟩,⟨Z1447,(R (R Z5457 u96 96) u106 106),Z1447,Z1447⟩,⟨(R u45 Z2393 45),Z6416,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3495,(R (R Z7334 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z796,Z4960,Z796,Z796⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5589,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),Z6656,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3737,(R Z7448 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4195,(R (R Z7638 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1095,Z5229,Z1095,Z1095⟩,⟨Z1969,Z5755,Z1969,Z1969⟩,⟨(R (R Z2864 u24 24) u64 64),Z6850,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z352 u103 103),Z4422,(R Z7714 u44 44),(R Z352 u103 103)⟩,⟨Z1358,(R Z5363 u96 96),Z1358,Z1358⟩,⟨Z2238,Z6156,Z2238,Z2238⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7179,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z568,Z4606,(R Z7836 u64 64),Z568⟩,⟨(R u29 Z1480 29),(R Z5488 u106 106),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2473,(R (R Z6484 u24 24) u88 88),Z2473,Z2473⟩,⟨Z3566,Z7357,Z3566,Z3566⟩⟩,⟨⟨Z920,(R Z4983 u103 103),Z920,Z920⟩,⟨(R Z1762 u106 106),(R Z5618 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2626,Z6755,Z2626,Z2626⟩,⟨Z3799,(R (R Z7468 u44 44) u80 80),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R (R Z7506 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z971,Z5012,Z971,Z971⟩,⟨Z1828,Z5663,Z1828,Z1828⟩,⟨(R u113 Z2708 113),(R (R Z6786 u44 44) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z181,Z4254,(R (R (R (R Z7660 u24 24) u44 44) u88 88) u104 104),Z181⟩,⟨(R Z1172 u24 24),(R Z5259 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2036,Z5803,Z2036,Z2036⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R (R Z6934 u24 24) u80 80) u88 88),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z479,Z4479,(R Z7751 u44 44),Z479⟩,⟨Z1407,(R Z5398 u106 106),Z1407,Z1407⟩,⟨(R u45 Z2306 45),Z6288,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3341,(R (R Z7235 u24 24) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z611,Z4925,Z611,Z611⟩,⟨(R u93 Z1531 93),(R Z5532 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),Z6556,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3639,(R Z7409 u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4064,Z7536,(R u1 Z44 1)⟩,⟨Z1005,(R Z5037 u106 106),Z1005,Z1005⟩,⟨(R Z1866 u104 104),(R Z5688 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2776,(R (R Z6819 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R Z270 u8 8),Z4294,(R (R Z7678 u24 24) u88 88),(R Z270 u8 8)⟩,⟨(R u93 Z1281 93),Z5281,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2133 u106 106),Z5988,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3007 60),(R Z7030 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z531,(R (R Z4528 u96 96) u106 106),(R Z7779 u44 44),Z531⟩,⟨Z1424,Z5437,Z1424,Z1424⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6340 u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3433,(R Z7302 u80 80),Z3433,Z3433⟩⟩,⟨⟨Z747,(R Z4945 u106 106),Z747,Z747⟩,⟨(R u93 Z1593 93),Z5554,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),(R Z6612 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3696,(R Z7435 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4094 u106 106),Z7592,(R u1 Z92 1)⟩,⟨Z1039,Z5212,Z1039,Z1039⟩,⟨Z1937,(R (R (R Z5725 u96 96) u103 103) u106 106),Z1937,Z1937⟩,⟨Z2820,Z6835,Z2820,Z2820⟩⟩,⟨⟨Z314,Z4350,Z7699,Z314⟩,⟨Z1341,Z5330,Z1341,Z1341⟩,⟨(R Z2211 u44 44),(R Z6044 u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7119,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z554,Z4575,(R Z7809 u104 104),Z554⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5465 u103 103),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u45 Z2397 45),Z6436,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3503,(R (R Z7340 u24 24) u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4967,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,(R Z5598 u96 96),Z1712,Z1712⟩,⟨(R u49 Z2590 49),Z6676,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3758,(R (R Z7452 u64 64) u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4204,(R (R Z7643 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1120,Z5237,Z1120,Z1120⟩,⟨(R Z1974 u104 104),(R Z5762 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2871,(R Z6855 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4430,(R Z7722 u64 64),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1368,(R Z5367 u96 96),Z1368,Z1368⟩,⟨Z2273,Z6192,Z2273,Z2273⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z7190 u24 24) u80 80) u88 88),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z576,(R Z4628 u103 103),(R Z7845 u64 64),Z576⟩,⟨(R u93 Z1486 93),Z5495,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6496,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3589,(R Z7371 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z926,Z4987,Z926,Z926⟩,⟨Z1786,(R (R Z5625 u103 103) u106 106),Z1786,Z1786⟩,⟨(R u60 Z2648 60),Z6760,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3826,(R (R (R Z7473 u44 44) u64 64) u80 80),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R (R Z7510 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z985,Z5016,Z985,Z985⟩,⟨Z1837,Z5667,Z1837,Z1837⟩,⟨Z2734,(R Z6790 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z186 72),Z4266,(R (R (R Z7664 u24 24) u88 88) u104 104),(R u72 Z186 72)⟩,⟨Z1191,(R Z5263 u96 96),Z1191,Z1191⟩,⟨Z2044,(R Z5823 u103 103),Z2044,Z2044⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6956,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z491 78),Z4496,Z7760,(R u78 Z491 78)⟩,⟨Z1411,Z5418,Z1411,Z1411⟩,⟨(R u109 Z2315 109),(R (R (R Z6304 u24 24) u80 80) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3355,(R Z7249 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z617 u80 80),(R Z4929 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5536 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),(R Z6568 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3645,(R (R (R Z7423 u24 24) u80 80) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4074,(R (R Z7568 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z1017,Z5047,Z1017,Z1017⟩,⟨Z1871,Z5698,Z1871,Z1871⟩,⟨(R Z2784 u126 126),(R (R Z6823 u24 24) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u78 Z281 78),Z4319,(R (R Z7683 u24 24) u88 88),(R u78 Z281 78)⟩,⟨(R u93 Z1293 93),(R Z5288 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2157 u44 44),Z5996,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3041,(R (R (R Z7070 u24 24) u80 80) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z537,(R Z4534 u96 96),Z7788,Z537⟩,⟨(R u60 Z1428 60),(R Z5446 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2357 109),Z6360,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3462,(R (R Z7308 u24 24) u88 88),Z3462,Z3462⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4952,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R Z1629 u64 64),(R Z5561 u103 103),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2556 113),(R Z6624 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3712,(R Z7439 u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4100,(R Z7609 u104 104),(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),Z5216,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1946,(R (R Z5732 u96 96) u106 106),Z1946,Z1946⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6841 u44 44),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z325 u8 8),Z4356,(R (R Z7705 u44 44) u104 104),(R Z325 u8 8)⟩,⟨Z1348,Z5343,Z1348,Z1348⟩,⟨Z2220,Z6080,Z2220,Z2220⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7127 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z558,(R Z4595 u106 106),(R (R Z7816 u64 64) u104 104),Z558⟩,⟨(R u29 Z1468 29),(R Z5473 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2421 109),(R (R Z6452 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3512,(R Z7345 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4971 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1733,(R Z5602 u96 96),Z1733,Z1733⟩,⟨(R u113 Z2604 113),Z6704,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3763,(R Z7456 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4212 u96 96),(R (R Z7647 u24 24) u88 88),(R Z163 u8 8)⟩,⟨Z1140,Z5241,Z1140,Z1140⟩,⟨Z1983,(R Z5769 u106 106),Z1983,Z1983⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6859 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z406,(R Z4438 u103 103),Z7735,Z406⟩,⟨Z1376,(R Z5374 u103 103),Z1376,Z1376⟩,⟨(R (R Z2289 u106 106) u124 124),Z6216,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R (R Z3315 u96 96) u124 124) u127 127),(R Z7197 u80 80),(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z3315 u96 96) u124 124) u127 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4650 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1492 93),Z5512,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),Z6516,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3613,Z7388,Z3613,Z3613⟩⟩,⟨⟨Z932,(R Z4994 u103 103),Z932,Z932⟩,⟨Z1800,(R Z5633 u106 106),Z1800,Z1800⟩,⟨Z2664,Z6769,Z2664,Z2664⟩,⟨Z3854,(R (R Z7482 u64 64) u80 80),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R Z7494 u44 44),(R u1 Z18 1)⟩,⟨Z958,(R Z5002 u96 96),Z958,Z958⟩,⟨(R Z1817 u103 103),(R Z5653 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2675 u124 124),Z6775,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u72 Z172 72),(R Z4226 u106 106),(R (R (R Z7652 u24 24) u88 88) u104 104),(R u72 Z172 72)⟩,⟨(R Z1147 u88 88),Z5249,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1998,(R Z5790 u103 103),Z1998,Z1998⟩,⟨(R u113 Z2928 113),(R Z6866 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4447,(R (R Z7741 u44 44) u104 104),(R u65 Z440 65)⟩,⟨Z1384,(R Z5383 u106 106),Z1384,Z1384⟩,⟨(R (R Z2294 u106 106) u124 124),Z6244,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3325,(R (R Z7227 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z595,Z4676,Z595,Z595⟩,⟨Z1500,Z5522,Z1500,Z1500⟩,⟨(R u113 Z2511 113),Z6533,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3618,(R Z7400 u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4054,Z7519,(R u1 Z36 1)⟩,⟨Z992,Z5024,Z992,Z992⟩,⟨Z1853,Z5675,Z1853,Z1853⟩,⟨(R u62 Z2749 62),Z6801,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4278,(R (R (R Z7670 u24 24) u44 44) u88 88),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),Z5271,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2056 u8 8),Z5853,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z6979 u24 24) u88 88),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4517 u96 96),(R (R Z7769 u44 44) u104 104),(R Z509 u106 106)⟩,⟨Z1416,Z5425,Z1416,Z1416⟩,⟨(R u109 Z2322 109),(R Z6316 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3385,Z7284,Z3385,Z3385⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4937,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1565 29),(R Z5544 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),Z6584,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3675,(R (R (R Z7428 u24 24) u80 80) u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R (R Z7573 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z1029,(R Z5200 u103 103),Z1029,Z1029⟩,⟨(R u109 Z1905 109),(R Z5712 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2796 63),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z4334,Z7688,(R u78 (R u72 Z287 72) 78)⟩,⟨Z1323,Z5299,Z1323,Z1323⟩,⟨(R Z2162 u44 44),Z6012,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3049 u124 124),Z7086,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z544,(R Z4558 u103 103),(R (R Z7798 u44 44) u104 104),Z544⟩,⟨(R u60 Z1433 60),(R Z5454 u96 96),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2384 45),(R (R Z6404 u24 24) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3488,Z7323,Z3488,Z3488⟩⟩,⟨⟨Z783,Z4957,Z783,Z783⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5577,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6644 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3722,(R (R Z7445 u80 80) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4108,(R (R Z7634 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z5226,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1960,(R Z5743 u96 96),Z1960,Z1960⟩,⟨Z2843,(R Z6847 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z334 72),Z4399,(R Z7710 u104 104),(R u72 Z334 72)⟩,⟨Z1355,Z5354,Z1355,Z1355⟩,⟨Z2235,(R (R Z6124 u24 24) u88 88),Z2235,Z2235⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7164,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z565,Z4602,(R Z7830 u44 44),Z565⟩,⟨(R u29 Z1474 29),(R (R Z5481 u103 103) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z6472 u24 24) u88 88),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3540,Z7353,Z3540,Z3540⟩⟩,⟨⟨Z905,(R Z4980 u96 96),Z905,Z905⟩,⟨(R Z1759 u106 106),Z5611,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2615 113),(R (R Z6752 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3774,(R (R Z7464 u80 80) u104 104),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R (R Z7503 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z967,(R Z5006 u96 96),Z967,Z967⟩,⟨Z1822,(R Z5657 u96 96),Z1822,Z1822⟩,⟨(R Z2680 u124 124),(R Z6782 u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u72 Z178 72),Z4232,(R (R Z7656 u24 24) u88 88),(R u72 Z178 72)⟩,⟨Z1167,Z5253,Z1167,Z1167⟩,⟨Z2032,(R Z5797 u106 106),Z2032,Z2032⟩,⟨(R u62 (R u60 Z2947 60) 62),Z6875,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z459,Z4452,(R (R Z7747 u64 64) u104 104),Z459⟩,⟨Z1395,(R Z5391 u103 103),Z1395,Z1395⟩,⟨(R u45 Z2302 45),Z6272,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3333,(R (R Z7232 u24 24) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z605,Z4922,Z605,Z605⟩,⟨(R u29 Z1505 29),Z5526,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),(R Z6544 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3633,(R Z7405 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4060,Z7526,(R u1 Z41 1)⟩,⟨Z999,(R Z5031 u103 103),Z999,Z999⟩,⟨Z1860,(R Z5682 u103 103),Z1860,Z1860⟩,⟨Z2764,(R Z6811 u44 44),Z2764,Z2764⟩⟩,⟨⟨Z247,(R Z4286 u106 106),(R (R Z7674 u24 24) u88 88),Z247⟩,⟨Z1254,(R Z5278 u106 106),Z1254,Z1254⟩,⟨(R u45 Z2090 45),Z5980,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7000 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z519,(R (R Z4524 u96 96) u103 103),(R Z7774 u104 104),Z519⟩,⟨(R u60 Z1420 60),Z5434,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2329,(R Z6332 u80 80),Z2329,Z2329⟩,⟨Z3424,(R Z7296 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4942,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5551 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2549 113),(R Z6600 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3689,(R (R (R Z7432 u24 24) u80 80) u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4088,(R (R (R Z7577 u24 24) u64 64) u88 88),(R u1 Z89 1)⟩,⟨(R Z1036 u88 88),Z5204,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1925,(R Z5719 u96 96),Z1925,Z1925⟩,⟨(R u63 Z2805 63),(R Z6832 u44 44),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4343 u106 106),(R Z7696 u64 64),(R u78 Z291 78)⟩,⟨Z1332,Z5318,Z1332,Z1332⟩,⟨Z2205,Z6024,Z2205,Z2205⟩,⟨(R u60 Z3056 60),(R (R Z7113 u24 24) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z548,Z4568,(R Z7803 u104 104),Z548⟩,⟨Z1453,(R Z5458 u96 96),Z1453,Z1453⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6424 u44 44),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3496,(R (R (R Z7335 u24 24) u88 88) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4961,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5592,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),Z6660,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3739,(R Z7449 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4196,(R (R Z7639 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1114,Z5230,Z1114,Z1114⟩,⟨(R Z1971 u104 104),Z5756,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6851,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4426 u96 96),(R Z7715 u44 44),(R u72 Z380 72)⟩,⟨Z1359,(R Z5364 u96 96),Z1359,Z1359⟩,⟨Z2239,Z6180,Z2239,Z2239⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7183,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z570,Z4608,Z7838,Z570⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5489 u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6485 u24 24) u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3569,(R Z7363 u44 44),Z3569,Z3569⟩⟩,⟨⟨Z921,(R Z4984 u106 106),Z921,Z921⟩,⟨(R Z1763 u106 106),Z5619,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2628,(R Z6756 u104 104),Z2628,Z2628⟩,⟨Z3800,(R (R Z7470 u44 44) u80 80),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R (R Z7507 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z979,(R Z5013 u103 103),Z979,Z979⟩,⟨Z1830,(R Z5664 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2713 113),(R Z6787 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z183,Z4256,(R (R (R Z7661 u24 24) u88 88) u104 104),Z183⟩,⟨Z1174,(R (R Z5260 u96 96) u103 103),Z1174,Z1174⟩,⟨Z2038,Z5807,Z2038,Z2038⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z6935 u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z483,(R Z4486 u106 106),Z7754,Z483⟩,⟨Z1408,(R Z5399 u106 106),Z1408,Z1408⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6296 u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3351,(R Z7241 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R Z612 u80 80),(R Z4926 u96 96),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5533 u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2519 113),Z6560,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3641,(R (R Z7410 u64 64) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4067,(R Z7546 u44 44),(R u1 Z45 1)⟩,⟨Z1009,(R Z5038 u106 106),Z1009,Z1009⟩,⟨(R Z1867 u104 104),(R Z5689 u106 106),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2781 u126 126),(R (R Z6820 u24 24) u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z4296,(R (R Z7679 u24 24) u88 88),(R u78 (R u72 Z275 72) 78)⟩,⟨(R u93 Z1286 93),(R (R Z5285 u103 103) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2144,Z5989,Z2144,Z2144⟩,⟨(R u60 Z3009 60),(R Z7035 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z533,(R Z4530 u96 96),Z7782,Z533⟩,⟨Z1425,Z5438,Z1425,Z1425⟩,⟨(R u45 Z2334 45),(R Z6344 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3434,(R Z7303 u80 80),Z3434,Z3434⟩⟩,⟨⟨Z748,Z4946,Z748,Z748⟩,⟨(R (R Z1604 u96 96) u127 127),Z5555,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u113 Z2553 113),(R Z6613 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3707,(R (R Z7436 u80 80) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4095 u106 106),Z7603,(R u1 Z99 1)⟩,⟨(R Z1040 u88 88),Z5213,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1940,(R (R Z5726 u96 96) u103 103),Z1940,Z1940⟩,⟨(R (R Z2834 u103 103) u127 127),Z6836,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z317,Z4351,Z7701,Z317⟩,⟨Z1342,Z5335,Z1342,Z1342⟩,⟨(R Z2212 u44 44),Z6052,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7120 u104 104),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z555,(R Z4590 u103 103),(R (R Z7811 u64 64) u104 104),Z555⟩,⟨(R Z1463 u124 124),(R Z5466 u106 106),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6440,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3505,(R (R Z7341 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4968 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,(R Z5599 u96 96),Z1723,Z1723⟩,⟨(R u49 Z2591 49),Z6680,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3759,(R (R Z7453 u80 80) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,Z4206,(R (R (R Z7644 u24 24) u88 88) u104 104),Z141⟩,⟨(R Z1121 u24 24),Z5238,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1976 u104 104),(R Z5763 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2877,(R (R Z6856 u44 44) u104 104),Z2877,Z2877⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z4432,(R Z7731 u64 64),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1369,(R Z5368 u96 96),Z1369,Z1369⟩,⟨Z2275,Z6196,Z2275,Z2275⟩,⟨(R (R (R (R Z3312 u96 96) u124 124) u126 126) u127 127),(R Z7191 u80 80),(R (R (R (R Z3312 u96 96) u124 124) u126 126) u127 127),(R (R (R (R Z3312 u96 96) u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z577,(R Z4631 u103 103),(R Z7847 u64 64),Z577⟩,⟨(R u93 Z1488 93),Z5499,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6500,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3591,(R Z7372 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z927,(R Z4991 u96 96),Z927,Z927⟩,⟨Z1788,(R Z5626 u103 103),Z1788,Z1788⟩,⟨Z2651,Z6766,Z2651,Z2651⟩,⟨Z3827,(R Z7476 u80 80),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3883,(R (R (R Z7511 u24 24) u64 64) u88 88),(R u65 Z30 65)⟩,⟨Z986,Z5017,Z986,Z986⟩,⟨Z1846,Z5668,Z1846,Z1846⟩,⟨(R u62 Z2736 62),(R (R Z6792 u64 64) u80 80),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z187,(R Z4270 u96 96),(R (R (R Z7665 u24 24) u88 88) u104 104),Z187⟩,⟨Z1193,(R Z5264 u96 96),Z1193,Z1193⟩,⟨Z2051,(R Z5824 u103 103),Z2051,Z2051⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z6972 u24 24) u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z496 78),Z4498,(R Z7762 u64 64),(R u78 Z496 78)⟩,⟨Z1412,Z5419,Z1412,Z1412⟩,⟨(R u109 Z2316 109),(R Z6308 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,Z7252,Z3357,Z3357⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4930 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1555 29),(R Z5537 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),(R Z6572 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3649,(R (R (R Z7424 u24 24) u80 80) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4077 u96 96),(R (R Z7569 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z1019,Z5196,Z1019,Z1019⟩,⟨(R u45 Z1873 45),(R Z5708 u96 96),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2785 u126 126),(R (R Z6824 u24 24) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4326 u96 96),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u78 Z282 78)⟩,⟨Z1307,(R Z5292 u106 106),Z1307,Z1307⟩,⟨(R Z2158 u44 44),(R Z6000 u104 104),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3045,(R Z7073 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z539,(R Z4535 u96 96),Z7792,Z539⟩,⟨(R u60 Z1429 60),(R Z5447 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6384,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3463,Z7310,Z3463,Z3463⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4953,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z5566 u106 106),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3713,(R Z7440 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4101,(R Z7610 u104 104),(R u1 Z103 1)⟩,⟨(R u29 Z1050 29),Z5217,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1948,(R (R Z5733 u96 96) u106 106),Z1948,Z1948⟩,⟨(R (R Z2838 u103 103) u127 127),Z6842,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4378 u96 96),(R Z7706 u104 104),(R u72 Z328 72)⟩,⟨Z1349,(R Z5345 u106 106),Z1349,Z1349⟩,⟨Z2222,Z6084,Z2222,Z2222⟩,⟨(R u62 Z3176 62),Z7140,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z560,(R Z4596 u106 106),(R (R Z7817 u64 64) u104 104),Z560⟩,⟨(R u29 Z1469 29),(R Z5474 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2435,(R (R Z6456 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3528,(R Z7346 u44 44),Z3528,Z3528⟩⟩,⟨⟨Z883,(R Z4972 u106 106),Z883,Z883⟩,⟨Z1735,(R Z5603 u96 96),Z1735,Z1735⟩,⟨(R u113 Z2605 113),(R Z6705 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3764,(R (R Z7460 u64 64) u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4216,(R (R Z7648 u24 24) u88 88),(R Z164 u8 8)⟩,⟨(R Z1142 u88 88),Z5242,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1984,(R Z5770 u106 106),Z1984,Z1984⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6860 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4440 u103 103),Z7736,(R u1 Z408 1)⟩,⟨Z1380,(R Z5375 u106 106),Z1380,Z1380⟩,⟨(R Z2290 u106 106),Z6220,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R Z3316 u96 96) u124 124) u126 126),(R Z7198 u80 80),(R (R (R Z3316 u96 96) u124 124) u126 126),(R (R (R Z3316 u96 96) u124 124) u126 126)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4651 u106 106),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 Z1493 93),(R Z5513 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),Z6520,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3614,(R Z7391 u64 64),Z3614,Z3614⟩⟩,⟨⟨Z933,(R Z4995 u106 106),Z933,Z933⟩,⟨(R Z1812 u103 103),(R Z5634 u106 106),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2666,Z6770,Z2666,Z2666⟩,⟨Z3858,(R (R Z7485 u64 64) u80 80),Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32113 ok32113)
