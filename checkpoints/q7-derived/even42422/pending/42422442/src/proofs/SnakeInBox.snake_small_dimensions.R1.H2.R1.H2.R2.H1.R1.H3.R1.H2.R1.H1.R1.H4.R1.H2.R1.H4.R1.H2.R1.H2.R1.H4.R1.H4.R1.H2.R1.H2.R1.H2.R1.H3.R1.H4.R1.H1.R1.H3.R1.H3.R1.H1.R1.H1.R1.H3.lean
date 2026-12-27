import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s16828 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896125307828606435400) (lf 57349) (lf 57349)) (node (lf 12416639157) (lf 16509747280) (lf 12416639157) (lf 12416639157)) (lf 7852564517) (lf 86865915412510)) (node (node (lf 110511187370117) (lf 13288824902) (lf 110511187370117) (lf 110511187370117)) (lf 44535120453701) (lf 2023543) (lf 117660831105108)) (node (node (lf 118208171548823) (lf 138003205521488) (lf 118208171548823) (lf 118208171548823)) (lf 1071978770662473870) (lf 3326245) (lf 123155503644696)) (node (node (lf 1315106070263537698) (lf 9530310670) (lf 1315106070263537698) (lf 1315106070263537698)) (lf 1827027) (lf 3482023) (lf 900806791725056030))) (node (node (node (lf 1335443) (lf 1130522262853320712) (lf 1335443) (lf 1335443)) (node (lf 2056371) (lf 882806689014251576) (lf 2056371) (lf 2056371)) (lf 7986798631) (lf 14362632278)) (node (node (lf 1171471) (lf 16510050422) (lf 1171471) (lf 1171471)) (lf 48933703852041) (lf 17249001657) (lf 85767544340496)) (node (node (lf 31337759301641) (lf 78074452492296) (lf 31337759301641) (lf 31337759301641)) (lf 64327135043605) (lf 3506497) (lf 963853888912883736)) (node (node (lf 1515687) (lf 882787997316579350) (lf 1515687) (lf 1515687)) (lf 778327) (lf 3383707) (lf 109963242962996))) (node (node (node (lf 10000375941) (lf 1130538755930636302) (lf 10000375941) (lf 10000375941)) (lf 21475369016) (lf 7449960523) (lf 1008905279020490804)) (node (node (lf 14161191059) (lf 1130533259983028262) (lf 14161191059) (lf 14161191059)) (lf 1679563) (lf 25636487262) (lf 15033171984)) (node (node (lf 972878684850651272) (lf 17180983304) (lf 972878684850651272) (lf 972878684850651272)) (lf 135804250415255) (lf 3424597) (lf 10469507100)) (node (node (lf 64325255864341) (lf 108862791794726) (lf 64325255864341) (lf 64325255864341)) (lf 141302345474265) (lf 702645109250031640) (lf 117661435084876))) (node (node (node (lf 10134560903) (lf 1130511268676403222) (lf 10134560903) (lf 10134560903)) (lf 918844288368394372) (lf 1958125) (lf 13086916672)) (node (node (lf 702645114753925252) (lf 972885282054144068) (lf 702645114753925252) (lf 702645114753925252)) (lf 130305886822541) (lf 3277079) (lf 8264843990133075312664)) (node (node (lf 8117414155484147122316) (lf 101164465455116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 53332287234073) (lf 3162467) (lf 8265042150715703230492)) (node (node (lf 65424633159703) (lf 13153992772) (lf 65424633159703) (lf 65424633159703)) (lf 1925351) (lf 1008913529116033048) (lf 1008905279020466228)))) (node (node (node (node (lf 548883) (lf 1130481580922486792) (lf 548883) (lf 548883)) (node (lf 1515701) (lf 130856380121176) (lf 1515701) (lf 1515701)) (lf 15906676901) (lf 89620801552414)) (node (node (lf 11476770955) (lf 14496235547) (lf 11476770955) (lf 11476770955)) (lf 48933703852103) (lf 7986667575) (lf 1008923977362178134)) (node (node (lf 118208171532435) (lf 118757658525784) (lf 118208171532435) (lf 118208171532435)) (lf 53331750363153) (lf 3309863) (lf 963853888912736280)) (node (node (lf 15369412773) (lf 107762072190996) (lf 15369412773) (lf 15369412773)) (lf 2056403) (lf 3252619) (lf 7527172388865490616350))) (node (node (node (lf 872488965) (lf 1130537656016338952) (lf 872488965) (lf 872488965)) (node (lf 4362575925) (lf 140751984590928) (lf 4362575925) (lf 4362575925)) (lf 16040911015) (lf 15033983072)) (node (node (lf 10671480971) (lf 891802896575283236) (lf 10671480971) (lf 10671480971)) (lf 99135754527527676485861384) (lf 16443449529) (lf 900806791724777488)) (node (node (lf 48929945329673) (lf 7231799291609604079624) (lf 48929945329673) (lf 48929945329673)) (lf 1761367) (lf 3293509) (lf 7896107267041817853976)) (node (node (lf 1351817) (lf 140747555340310) (lf 1351817) (lf 1351817)) (lf 1843423) (lf 107212852920336) (lf 12214337590))) (node (node (node (lf 13221666949) (lf 1130504671472320532) (lf 13221666949) (lf 13221666949)) (lf 680003) (lf 1941613) (lf 900819985864613942)) (node (node (lf 29139004497941) (lf 1130511270958104632) (lf 29139004497941) (lf 29139004497941)) (lf 1679437) (lf 3350935) (lf 1008906378532012048)) (node (node (lf 1302683) (lf 828737105206640648) (lf 1302683) (lf 1302683)) (lf 8191327264458147414166) (lf 3424599) (lf 117658213859356)) (node (node (lf 134702322458773) (lf 134151559610406) (lf 134702322458773) (lf 134702322458773)) (lf 140752589668568) (lf 10201096216) (lf 123159664394326))) (node (node (node (lf 13355835527) (lf 1130522263792844822) (lf 13355835527) (lf 13355835527)) (lf 1630279) (lf 7986913395) (lf 123156241842240)) (node (node (lf 810733705035423876) (lf 1130538759554515012) (lf 810733705035423876) (lf 810733705035423876)) (lf 1062970472097464460) (lf 3440925) (lf 711652308303462424)) (node (node (lf 999886538786652302) (lf 118756651761676) (lf 999886538786652302) (lf 999886538786652302)) (lf 15101272265) (lf 3178857) (lf 10603724830)) (node (node (lf 9076653869361651925158) (lf 135253084520516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1990851) (lf 85766403784732) (lf 918833285667848244)))) (node (node (node (node (lf 1335429) (lf 16845438984) (lf 1335429) (lf 1335429)) (node (lf 1564861) (lf 16509747304) (lf 1564861) (lf 1564861)) (lf 1099008066820014244) (lf 1335342)) (node (node (lf 15944059559947) (lf 1269864) (lf 15944059559947) (lf 15944059559947)) (lf 48933166964745) (lf 16577781975) (lf 810731499300257808)) (node (node (lf 7895918115861830975622) (lf 1130538760896692312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16309215443) (lf 3211577) (lf 810731501447970840)) (node (node (lf 10847144907794593103878) (lf 135249863294996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 15101305037) (lf 3219847) (lf 963857187447930910))) (node (node (node (lf 2483134469) (lf 1130494775330652172) (lf 2483134469) (lf 2483134469)) (lf 499765) (lf 1108016365720617126) (lf 98960543318068)) (node (node (lf 44531361898509) (lf 1130537657895387172) (lf 44531361898509) (lf 44531361898509)) (lf 119310502109321) (lf 140753998905528) (lf 376848)) (node (node (lf 119307280507029) (lf 90169080578056) (lf 119307280507029) (lf 119307280507029)) (lf 65426915254295) (lf 3293511) (lf 963853888913047576)) (node (node (lf 61026049777679) (lf 107763145932836) (lf 61026049777679) (lf 61026049777679)) (lf 1826975) (lf 13086752784) (lf 13690830912))) (node (node (node (lf 2617319431) (lf 1130533258775068692) (lf 2617319431) (lf 2617319431)) (lf 1728707) (lf 130307833233612) (lf 1008906383028650038)) (node (node (lf 86321931657363) (lf 138001058168888) (lf 86321931657363) (lf 86321931657363)) (lf 59928820162629) (lf 3547567) (lf 123151745286160)) (node (node (lf 1279055281468424212) (lf 1107960283043332104) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 1777753) (lf 3539291) (lf 7527082315773431414812)) (node (node (lf 9002839869819446395028) (lf 108863999754296) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 942183) (lf 83567380529176) (lf 109956800512046))) (node (node (node (lf 1122313) (lf 1130538756467507222) (lf 1122313) (lf 1122313)) (lf 12027736550504384708614) (lf 2007157) (lf 109956800512067)) (node (node (lf 47832447000599) (lf 1130522267014070342) (lf 47832447000599) (lf 47832447000599)) (lf 16040845511) (lf 3408159) (lf 7895918115857467949080)) (node (node (lf 303139) (lf 17181016076) (lf 303139) (lf 303139)) (lf 778323) (lf 3309929) (lf 117658348077086)) (node (node (lf 1515577) (lf 13288407110) (lf 1515577) (lf 1515577)) (lf 7315726437) (lf 918820090991370268) (lf 109956800512064)))) (node (node (node (node (lf 1335431) (lf 1130511267736879112) (lf 1335431) (lf 1335431)) (node (lf 1564851) (lf 135255903092846) (lf 1564851) (lf 1564851)) (lf 7047274567) (lf 1335360)) (node (node (lf 85771370446980) (lf 15973179502) (lf 85771370446980) (lf 85771370446980)) (lf 57730333745221) (lf 1112522164304265398) (lf 83568521052176)) (node (node (lf 7896026205551422750854) (lf 1130537662861443182) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 64327135158293) (lf 3350935) (lf 819738700702728216)) (node (node (lf 1035927981061849222) (lf 107762206408726) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1826911) (lf 3441021) (lf 688174))) (node (node (node (lf 4630814725) (lf 16845488142) (lf 4630814725) (lf 4630814725)) (lf 12819284126) (lf 1621353597059760200) (lf 98966985932852)) (node (node (lf 1225023080250851340) (lf 1130512369261789222) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 118760746303624) (lf 25502318652) (lf 13422362640)) (node (node (lf 972861642219094152) (lf 118756383326216) (lf 972861642219094152) (lf 972861642219094152)) (lf 119311441748119) (lf 3391821) (lf 6641539521041959993372)) (node (node (lf 12282388627) (lf 135250937036836) (lf 12282388627) (lf 12282388627)) (lf 193520556818520) (lf 10939432976) (lf 112163608428616))) (node (node (node (lf 2617434119) (lf 16845553686) (lf 2617434119) (lf 2617434119)) (lf 125907840344261) (lf 1648378493627318318) (lf 112161125400640)) (node (node (lf 99516339658901) (lf 1130538758749208632) (lf 99516339658901) (lf 99516339658901)) (lf 12249124497688531386436) (lf 3326217) (lf 85772107743256)) (node (node (lf 846763051944411276) (lf 81373255860236) (lf 846763051944411276) (lf 846763051944411276)) (lf 53332287348809) (lf 3473761) (lf 85767544635420)) (node (node (lf 31339772698647) (lf 134152767569976) (lf 31339772698647) (lf 31339772698647)) (lf 1892581) (lf 900827138058944536) (lf 1008923970718318638))) (node (node (node (lf 9740205143286557491204) (lf 16845832248) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 15503909063) (lf 13724904574675183108148) (lf 112155823800387)) (node (node (lf 100615582834835) (lf 1130534361642156102) (lf 100615582834835) (lf 100615582834835)) (lf 122059348295822) (lf 3178789) (lf 109961363914776)) (node (node (lf 1351843) (lf 107761669537806) (lf 1351843) (lf 1351843)) (lf 1810643) (lf 3244397) (lf 810734798640676894)) (node (node (lf 35737953542169) (lf 14496235600) (lf 35737953542169) (lf 35737953542169)) (lf 7852630117) (lf 10603749406) (lf 117653516222528))))) (node (node (node (node (node (lf 155653) (lf 1008916274136907848) (lf 155653) (lf 155653)) (node (lf 1515703) (lf 2097232) (lf 1515703) (lf 1515703)) (lf 6778560549) (lf 107212987432990)) (node (node (lf 13490135177) (lf 16845946950) (lf 13490135177) (lf 13490135177)) (lf 48933166964805) (lf 7986896983) (lf 123156241842260)) (node (node (lf 118207768879239) (lf 16845176912) (lf 118207768879239) (lf 118207768879239)) (lf 53331750395977) (lf 3162407) (lf 83567179055128)) (node (node (lf 1315106069256880132) (lf 134149948997646) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1827019) (lf 3228021) (lf 918821190502973470))) (node (node (node (lf 1597587) (lf 137997836943368) (lf 1597587) (lf 1597587)) (node (lf 2056347) (lf 101162049732664) (lf 2056347) (lf 2056347)) (lf 6912794663) (lf 14362001475)) (node (node (lf 17043571204107) (lf 16846340214) (lf 17043571204107) (lf 17043571204107)) (lf 57729796874249) (lf 16577667257) (lf 10603446288)) (node (node (lf 48929945346057) (lf 81372987424776) (lf 48929945346057) (lf 48929945346057)) (lf 12544308436063486623812) (lf 3522881) (lf 1008889885857677336)) (node (node (lf 1368201) (lf 891795194960723990) (lf 1368201) (lf 1368201)) (lf 6376054815) (lf 3408255) (lf 112162266251316))) (node (node (node (lf 11074117765) (lf 16845537300) (lf 11074117765) (lf 11074117765)) (lf 565315) (lf 16040960235) (lf 1008913530995081268)) (node (node (lf 14161207443) (lf 1130534359494672422) (lf 14161207443) (lf 14161207443)) (lf 15772262603) (lf 2105569) (lf 123151745138704)) (node (node (lf 237595) (lf 7305658325498614562824) (lf 237595) (lf 237595)) (lf 135804116164807) (lf 3539285) (lf 109961632350236)) (node (node (lf 64324987297813) (lf 11140726822) (lf 64324987297813) (lf 64324987297813)) (lf 123709958095064) (lf 734173610880778264) (lf 123158993305676))) (node (node (node (lf 13355786375) (lf 1130512368188047382) (lf 13355786375) (lf 13355786375)) (lf 8412634141899923931268) (lf 2105583) (lf 117658683621440)) (node (node (lf 810733705035423890) (lf 1130522266879852612) (lf 810733705035423890) (lf 810733705035423890)) (lf 1062970472097464516) (lf 3326231) (lf 86871619387416)) (node (node (lf 1288081172555055126) (lf 107761535320076) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 15101272279) (lf 3195235) (lf 918820091528314908)) (node (node (lf 135802505322663) (lf 118760409858116) (lf 135802505322663) (lf 135802505322663)) (lf 1990887) (lf 711654507528044572) (lf 7527172400960118521908)))) (node (node (node (node (lf 1106053) (lf 1130484879457419272) (lf 1106053) (lf 1106053)) (node (lf 12416622745) (lf 135254426697816) (lf 12416622745) (lf 12416622745)) (lf 16443547845) (lf 86867056287774)) (node (node (lf 11476787339) (lf 14496784472) (lf 11476787339) (lf 11476787339)) (lf 57729796874311) (lf 13798700558169410289718) (lf 702645106632753168)) (node (node (lf 100615985488007) (lf 138003205652568) (lf 100615985488007) (lf 100615985488007)) (lf 1513254010118275088) (lf 3326247) (lf 6715425574329711493144)) (node (node (lf 1026919682161262724) (lf 9932767252) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 2056395) (lf 3342711) (lf 900806792530427934))) (node (node (node (lf 1409359877) (lf 1130538755527983112) (lf 1409359877) (lf 1409359877)) (node (lf 4362575901) (lf 135247849914448) (lf 4362575901) (lf 4362575901)) (lf 16577781959) (lf 98966985670702)) (node (node (lf 10671480967) (lf 1130512369127571492) (lf 10671480967) (lf 10671480967)) (lf 119310502125765) (lf 17248755897) (lf 918821190502694928)) (node (node (lf 48932092846101) (lf 7305586267904576503816) (lf 48932092846101) (lf 48932092846101)) (lf 65426915254355) (lf 3342661) (lf 8265042148516679974936)) (node (node (lf 1515657) (lf 140747555536918) (lf 1515657) (lf 1515657)) (lf 15101321375) (lf 98966985670672) (lf 12214501430))) (node (node (node (lf 13221798021) (lf 1130512368053829652) (lf 13221798021) (lf 13221798021)) (lf 1614019) (lf 1639370194860933196) (lf 100066497560630)) (node (node (lf 46731190542357) (lf 1130512370469748792) (lf 46731190542357) (lf 46731190542357)) (lf 44535388921925) (lf 3416479) (lf 109955995140112)) (node (node (lf 1269907) (lf 9076680864566774104072) (lf 1269907) (lf 1269907)) (lf 9076798002144061571222) (lf 3359067) (lf 123155772080156)) (node (node (lf 6936804533563976614036) (lf 135251071254566) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 140752589652184) (lf 810737553325326360) (lf 1008905279020367918))) (node (node (node (lf 11208417415) (lf 137998776467478) (lf 11208417415) (lf 11208417415)) (lf 12027736550504451858498) (lf 16443662547) (lf 123158389325888)) (node (node (lf 1237015) (lf 138001997496390) (lf 1237015) (lf 1237015)) (lf 1062970472097415308) (lf 3490077) (lf 7379409281792660979736)) (node (node (lf 999903581552459926) (lf 9396092940) (lf 999903581552459926) (lf 999903581552459926)) (lf 15101272217) (lf 3211625) (lf 109961766567966)) (node (node (lf 9076653869361651925142) (lf 17181474884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1990819) (lf 107212853215260) (lf 1008905279020630068)))) (node (node (node (node (lf 1597573) (lf 1130493675550572552) (lf 1597573) (lf 1597573)) (node (lf 1548467) (lf 2097256) (lf 1548467) (lf 1548467)) (lf 1892455) (lf 12080930868)) (node (node (lf 42333143965709) (lf 2056296) (lf 42333143965709) (lf 42333143965709)) (lf 57729259986953) (lf 16577781943) (lf 83567178874896)) (node (node (lf 7896026205551489900690) (lf 138005084799080) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 14430134419) (lf 3277113) (lf 7896017195049270280216)) (node (node (lf 10847144912192639614982) (lf 17181081620) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 15101304989) (lf 3375485) (lf 8265105202209998159902))) (node (node (node (lf 4630618117) (lf 1130512367516958732) (lf 4630618117) (lf 4630618117)) (lf 499741) (lf 1621353597059760200) (lf 107214463828020)) (node (node (lf 44531361898505) (lf 1130538757407031332) (lf 44531361898505) (lf 44531361898505)) (lf 118760746303684) (lf 140753864687800) (lf 12080021520)) (node (node (lf 119307280507017) (lf 107761266884616) (lf 119307280507017) (lf 119307280507017)) (lf 65426780905495) (lf 3342663) (lf 1008889885857841176)) (node (node (lf 12282405043) (lf 11006509092) (lf 12282405043) (lf 12282405043)) (lf 1843297) (lf 109962102112272) (lf 688192))) (node (node (node (lf 4764803079) (lf 1130537656821645332) (lf 4764803079) (lf 4764803079)) (lf 46734412161093) (lf 1957999) (lf 109962102112320)) (node (node (lf 99516071190675) (lf 1130533261190987832) (lf 99516071190675) (lf 99516071190675)) (lf 44535388872717) (lf 3178761) (lf 109956800512016)) (node (node (lf 1279055281468424204) (lf 140746615816200) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 53332287348821) (lf 3318163) (lf 8264952078723155656732)) (node (node (lf 9002857884217955877012) (lf 12348686392) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 843843) (lf 107212584779800) (lf 963882476215304238))) (node (node (node (lf 40133315338247) (lf 16845668388) (lf 40133315338247) (lf 40133315338247)) (lf 14430052551) (lf 7852679221) (lf 109964249694280)) (node (node (lf 47832447049751) (lf 108862053875782) (lf 47832447049751) (lf 47832447049751)) (lf 14966907023) (lf 3440927) (lf 98966247473176)) (node (node (lf 319523) (lf 90169483231246) (lf 319523) (lf 319523)) (lf 680011) (lf 3342697) (lf 123155906297886)) (node (node (lf 35737953558581) (lf 134153707094086) (lf 35737953558581) (lf 35737953558581)) (lf 7852597349) (lf 85767544659996) (lf 963880277192015936)))) (node (node (node (node (lf 1597575) (lf 1130512367248523272) (lf 1597575) (lf 1597575)) (node (lf 1564843) (lf 135256305746036) (lf 1564843) (lf 1564843)) (lf 7047274535) (lf 548928)) (node (node (lf 112159649513604) (lf 16846274670) (lf 112159649513604) (lf 112159649513604)) (lf 48933166948361) (lf 17249001717) (lf 10469212176)) (node (node (lf 1253401) (lf 1130538762373087342) (lf 1253401) (lf 1253401)) (lf 64327403610181) (lf 3375425) (lf 900803493190172696)) (node (node (lf 1368229) (lf 135249997512726) (lf 1368229) (lf 1368229)) (lf 6510338135) (lf 3506557) (lf 14362001454))) (node (node (node (lf 9463472261) (lf 1130494775464869902) (lf 9463472261) (lf 9463472261)) (lf 175926223011896) (lf 197919140266056) (lf 98961684193332)) (node (node (lf 1225023080250851336) (lf 137999850012710) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 118760746287240) (lf 25502253116) (lf 13690830864)) (node (node (lf 972878684850667668) (lf 9127657480) (lf 972878684850667668) (lf 972878684850667668)) (lf 122610110881991) (lf 3244369) (lf 711654507326717980)) (node (node (lf 1482805) (lf 17181212708) (lf 1482805) (lf 1482805)) (lf 193520556818512) (lf 5637693456) (lf 13422461000))) (node (node (node (lf 4764917767) (lf 1130493676490096662) (lf 4764917767) (lf 4764917767)) (lf 112713432342661) (lf 1958123) (lf 112163272884288)) (node (node (lf 99516071190661) (lf 891820488761327684) (lf 99516071190661) (lf 99516071190661)) (lf 130305886871749) (lf 3457297) (lf 702645107840745496)) (node (node (lf 990878240020267148) (lf 82472767504396) (lf 990878240020267148) (lf 990878240020267148)) (lf 53332287348761) (lf 3490145) (lf 963856087936139292)) (node (node (lf 65424767508519) (lf 135252279214136) (lf 65424767508519) (lf 65424767508519)) (lf 1990885) (lf 918817891968114712) (lf 7379517383576880857140))) (node (node (node (lf 9740205143287027277830) (lf 13154607172) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 14430036103) (lf 16443662517) (lf 112163272949836)) (node (node (lf 118207768879251) (lf 1130537660177088582) (lf 118207768879251) (lf 118207768879251)) (lf 130855441318030) (lf 3195173) (lf 112160387203096)) (node (node (lf 1368227) (lf 108861181181966) (lf 1368227) (lf 1368227)) (lf 1810635) (lf 3211631) (lf 7896017198347805163550)) (node (node (lf 1405154423445291032) (lf 852048) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 7315693637) (lf 810737553727979550) (lf 123151745450048))))) (node (node (node (node (node (lf 286727) (lf 1008923970718318676) (lf 286727) (lf 286727)) (node (lf 12416639129) (lf 14496366680) (lf 12416639129) (lf 12416639129)) (lf 16443613413) (lf 900806791725080606)) (node (node (lf 900803497552822404) (lf 1269840) (lf 900803497552822404) (lf 900803497552822404)) (lf 57729259987013) (lf 7986896951) (lf 123151745450051)) (node (node (lf 118209782161559) (lf 138004682096720) (lf 118209782161559) (lf 118209782161559)) (lf 44535388905489) (lf 3211559) (lf 900803493190025240)) (node (node (lf 10773348927598900822020) (lf 135249460641806) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 2056415) (lf 3309941) (lf 86867056263198))) (node (node (node (lf 7158066364012550996100) (lf 1130533257969762312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9224227824150015983770) (lf 1107993268392165444) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16577847527) (lf 15033720928)) (node (node (lf 25839664226311) (lf 2097403) (lf 25839664226311) (lf 25839664226311)) (lf 57730333745161) (lf 17248985305) (lf 810734797835190288)) (node (node (lf 48932092846103) (lf 82472499068936) (lf 48932092846103) (lf 48932092846103)) (lf 12544182333624451366932) (lf 3547567) (lf 7527172385566955733016)) (node (node (lf 12416508041) (lf 891795196571336726) (lf 12416508041) (lf 12416508041)) (lf 778271) (lf 3506559) (lf 12080283700))) (node (node (node (lf 13221601413) (lf 1130493676355878932) (lf 13221601413) (lf 13221601413)) (lf 581699) (lf 15906726091) (lf 100066497396790)) (node (node (lf 7748434236364146507923) (lf 1130537658029604902) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1925323) (lf 3187075) (lf 98961684070416)) (node (node (lf 253979) (lf 7231952413996934955016) (lf 253979) (lf 253979)) (lf 135804116066455) (lf 3359063) (lf 112160655638556)) (node (node (lf 93091568025198314593337364) (lf 118758396592166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1153045214564942040) (lf 711652308504789016) (lf 14362001492))) (node (node (node (lf 10134610055) (lf 85222218137622) (lf 10134610055) (lf 10134610055)) (lf 1026930679425286276) (lf 2105581) (lf 117653516083264)) (node (node (lf 810731505810817156) (lf 107762542248004) (lf 810731505810817156) (lf 810731505810817156)) (lf 990904631520952460) (lf 3375389) (lf 711652307095502872)) (node (node (lf 1288081172555055118) (lf 108861046964236) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 14564384969) (lf 3228003) (lf 1008892084881096732)) (node (node (lf 135801968320663) (lf 13154189380) (lf 135801968320663) (lf 135801968320663)) (lf 1892515) (lf 10940022812) (lf 7896107282434980642868)))) (node (node (node (node (lf 1138821) (lf 1130485978969063432) (lf 1138821) (lf 1138821)) (node (lf 1515673) (lf 17181638744) (lf 1515673) (lf 1515673)) (lf 16443547813) (lf 963859941058854942)) (node (node (lf 7453250302387237781643) (lf 16846094424) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 44535120453641) (lf 16577880279) (lf 711652306021711888)) (node (node (lf 118208171532423) (lf 1130533263338471512) (lf 118208171532423) (lf 118208171532423)) (lf 1728595) (lf 3424565) (lf 7379508360984463310872)) (node (node (lf 56628540203047) (lf 9932963860) (lf 56628540203047) (lf 56628540203047)) (lf 1663131) (lf 3449251) (lf 918821191039942686))) (node (node (node (lf 2483101701) (lf 10403020812) (lf 2483101701) (lf 2483101701)) (lf 532541) (lf 16577781927) (lf 10939269166)) (node (node (lf 86871016292486) (lf 1130522264732368932) (lf 86871016292486) (lf 86871016292486)) (lf 110514274869385) (lf 140753999134904) (lf 86867055984656)) (node (node (lf 48932092846089) (lf 675614716265152520) (lf 48932092846089) (lf 48932092846089)) (lf 65426915254343) (lf 3162439) (lf 918817892505059352)) (node (node (lf 101166211170440) (lf 91270471270436) (lf 101166211170440) (lf 101166211170440)) (lf 1827031) (lf 10939269136) (lf 123157516910646))) (node (node (node (lf 1006706695) (lf 85222083919892) (lf 1006706695) (lf 1006706695)) (lf 1630403) (lf 15906726093) (lf 100061195821110)) (node (node (lf 46732801155093) (lf 138001057972280) (lf 46732801155093) (lf 46732801155093)) (lf 59928820162635) (lf 3449251) (lf 112155286831120)) (node (node (lf 1269899) (lf 1153029265873731592) (lf 1269899) (lf 1269899)) (lf 9076770979996205891734) (lf 3391835) (lf 85767544487964)) (node (node (lf 9002857885867424759972) (lf 17181229094) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 843877) (lf 819738699561877528) (lf 5637668910))) (node (node (node (lf 13355901063) (lf 1130534358420930582) (lf 13355901063) (lf 13355901063)) (lf 12027736542807803314182) (lf 16577880275) (lf 918844288233209928)) (node (node (lf 30238650343447) (lf 972886377069330459) (lf 30238650343447) (lf 30238650343447)) (lf 16040681671) (lf 3522845) (lf 7526983234382605828120)) (node (node (lf 999903581552459918) (lf 134149814779916) (lf 999903581552459918) (lf 999903581552459918)) (lf 14564270233) (lf 3228009) (lf 112160789856286)) (node (node (lf 9076626847213796245654) (lf 13288210502) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8929278100447367282850) (lf 900805692213452828) (lf 8265105214304626065460)))) (node (node (node (node (lf 1138823) (lf 1130494775062216712) (lf 1138823) (lf 1138823)) (node (lf 1548459) (lf 135255768875116) (lf 1548459) (lf 1548459)) (lf 7449944167) (lf 12215148598)) (node (node (lf 112710479093899) (lf 15838961772) (lf 112710479093899) (lf 112710479093899)) (lf 57729796874309) (lf 16577650871) (lf 900803493189845008)) (node (node (lf 7896026202252887867526) (lf 138005219033192) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 16309182611) (lf 3359035) (lf 8264952076524132401176)) (node (node (lf 12282290311) (lf 1153029266679037972) (lf 12282290311) (lf 12282290311)) (lf 14832738461) (lf 3391869) (lf 12080021550))) (node (node (node (lf 2483200005) (lf 1130537656284774412) (lf 2483200005) (lf 2483200005)) (lf 12685058205) (lf 197919140266084) (lf 900818892459933748)) (node (node (lf 44531361882121) (lf 1130504672680280102) (lf 44531361882121) (lf 44531361882121)) (lf 110514207752328) (lf 2056435) (lf 12214255632)) (node (node (lf 119307280490633) (lf 108860778528776) (lf 119307280490633) (lf 119307280490633)) (lf 103366625961301253300994070) (lf 3457353) (lf 8265105198911463276568)) (node (node (lf 12148170899) (lf 11006705700) (lf 12148170899) (lf 12148170899)) (lf 53332690018385) (lf 109964249595920) (lf 14362001472))) (node (node (node (lf 2617368583) (lf 1130538756333289492) (lf 2617368583) (lf 2617368583)) (lf 97926681079912863791333380) (lf 7449960495) (lf 109955995164736)) (node (node (lf 99516339626131) (lf 1130534360702631992) (lf 99516339626131) (lf 99516339626131)) (lf 59928820162573) (lf 3211529) (lf 1008916274136809488)) (node (node (lf 103914386137229) (lf 1107960283043528712) (lf 103914386137229) (lf 103914386137229)) (lf 48934106603593) (lf 3375457) (lf 819740898383806492)) (node (node (lf 9002857885867424645268) (lf 118759604551736) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 942147) (lf 900809545872900120) (lf 117653516222510))) (node (node (node (lf 40133852274697) (lf 11141341222) (lf 40133852274697) (lf 40133852274697)) (lf 15503794375) (lf 7852564533) (lf 963880284506996808)) (node (node (lf 84023517546404981246148614) (lf 138001997692998) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 16040648847) (lf 3490079) (lf 100065759117336)) (node (node (lf 352291) (lf 91268994875406) (lf 352291) (lf 352291)) (lf 1558297153620230170) (lf 3178861) (lf 86865713938462)) (node (node (lf 31339772813337) (lf 135253218738246) (lf 31339772813337) (lf 31339772813337)) (lf 7047258181) (lf 963856087936163868) (lf 1008916274136809536)))) (node (node (node (node (lf 1204363) (lf 85221278613512) (lf 1204363) (lf 1204363)) (node (lf 2056383) (lf 17181868148) (lf 2056383) (lf 2056383)) (lf 7986864231) (lf 1335380)) (node (node (lf 112160656171146) (lf 16375832692) (lf 112160656171146) (lf 112160656171146)) (lf 57729259970569) (lf 16577896665) (lf 810733698323546128)) (node (node (lf 13745439023113) (lf 1130538762775740532) (lf 13745439023113) (lf 13745439023113)) (lf 48933972254741) (lf 3408193) (lf 918817891968090136)) (node (node (lf 12416508069) (lf 7305658333195195957270) (lf 12416508069) (lf 12416508069)) (lf 794719) (lf 3539325) (lf 15033172014))) (node (node (node (lf 10000343173) (lf 1130512367651176462) (lf 10000343173) (lf 10000343173)) (lf 175926223011896) (lf 197919140249672) (lf 963869282075697204)) (node (node (lf 1543675923) (lf 1130522264866586662) (lf 1543675923) (lf 1543675923)) (lf 1663051) (lf 25636552814) (lf 688144)) (node (node (lf 7969822186296669536392) (lf 134149546344456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 135804250415303) (lf 3375445) (lf 711654508668895260)) (node (node (lf 31339638464533) (lf 101166210285606) (lf 31339638464533) (lf 31339638464533)) (lf 193520556769360) (lf 123151745310736) (lf 117661166649416))) (node (node (node (lf 4765048839) (lf 1130494776001740822) (lf 4765048839) (lf 4765048839)) (lf 125907571875973) (lf 1958119) (lf 10939433024)) (node (node (lf 99516339626117) (lf 1130512371275055172) (lf 99516339626117) (lf 99516339626117)) (lf 130306960629957) (lf 3522833) (lf 6641530511643681980440)) (node (node (lf 990895282651873428) (lf 90169349013516) (lf 990895282651873428) (lf 990895282651873428)) (lf 53332287332425) (lf 3514795) (lf 1008892084880932892)) (node (node (lf 65424767508503) (lf 17181376568) (lf 65424767508503) (lf 65424767508503)) (lf 1876163) (lf 918841536568459288) (lf 7527091336166825705524))) (node (node (node (lf 9740205143287027277828) (lf 16845930564) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 8486466154191170060422) (lf 16443547829) (lf 117658683621460)) (node (node (lf 87421443301511) (lf 1130538759688732742) (lf 87421443301511) (lf 87421443301511)) (lf 130856783528078) (lf 3227941) (lf 10201235480)) (node (node (lf 1400995) (lf 9530114062) (lf 1400995) (lf 1400995)) (lf 2056413) (lf 3285391) (lf 8264952079822667284510)) (node (node (lf 12416639157) (lf 15838576720) (lf 12416639157) (lf 12416639157)) (lf 7315693605) (lf 810734798842003486) (lf 1008923970718318656))))) (node (node (node (node (node (lf 548871) (lf 1130480481410842632) (lf 548871) (lf 548871)) (node (lf 12416622745) (lf 129756868477016) (lf 12416622745) (lf 12416622745)) (lf 15906676933) (lf 900827138461597726)) (node (node (lf 9597722763) (lf 2056272) (lf 9597722763) (lf 9597722763)) (lf 40136939708425) (lf 7986798679) (lf 123158389325908)) (node (node (lf 100615985488019) (lf 138005084799056) (lf 100615985488019) (lf 100615985488019)) (lf 53331750395921) (lf 3260711) (lf 83568521232408)) (node (node (lf 12148056197) (lf 91269397528596) (lf 12148056197) (lf 12148056197)) (lf 1728715) (lf 3211639) (lf 963857187447767070))) (node (node (node (lf 1089541) (lf 1130534357481406472) (lf 1089541) (lf 1089541)) (node (lf 1548349) (lf 1107993268392362052) (lf 1548349) (lf 1548349)) (lf 16040911047) (lf 15033172035)) (node (node (lf 25840603766799) (lf 1130504672546062372) (lf 25840603766799) (lf 25840603766799)) (lf 99135164195684672269221896) (lf 17248985273) (lf 86865713807376)) (node (node (lf 31337759285257) (lf 6124994647185017716744) (lf 31337759285257) (lf 31337759285257)) (lf 12544308436063486623764) (lf 3195205) (lf 900803493995544600)) (node (node (lf 1515685) (lf 82470352060438) (lf 1515685) (lf 1515685)) (lf 15101321431) (lf 3539327) (lf 123157382692916))) (node (node (node (lf 11074183301) (lf 1130494775867523092) (lf 11074183301) (lf 11074183301)) (lf 614467) (lf 9224444023324234301610) (lf 100060054945846)) (node (node (lf 1220629) (lf 1130538757541249062) (lf 1220629) (lf 1220629)) (lf 1663115) (lf 3318163) (lf 1008905279020367888)) (node (node (lf 1286299) (lf 828737103596027912) (lf 1286299) (lf 1286299)) (lf 9076798002144061571270) (lf 3408215) (lf 10469670940)) (node (node (lf 134702859460757) (lf 11140923430) (lf 134702859460757) (lf 134702859460757)) (lf 140752589668572) (lf 10939990040) (lf 15033172052))) (node (node (node (lf 11208351879) (lf 137998776270870) (lf 11208351879) (lf 11208351879)) (lf 1026932878448541828) (lf 17181819116) (lf 117660831105088)) (node (node (lf 810733704834072708) (lf 138001863475268) (lf 810733704834072708) (lf 810733704834072708)) (lf 1062962225558880396) (lf 3391773) (lf 6641539518842936737816)) (node (node (lf 855771350710796430) (lf 9395896332) (lf 855771350710796430) (lf 855771350710796430)) (lf 14564384921) (lf 3309923) (lf 98966650126366)) (node (node (lf 7010591510958326464662) (lf 134153572876356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1990891) (lf 89620667170844) (lf 8265042163909842763828)))) (node (node (node (node (lf 1204357) (lf 10402988040) (lf 1204357) (lf 1204357)) (node (lf 1414163271698956314) (lf 16375513192) (lf 1414163271698956314) (lf 1414163271698956314)) (lf 15369543845) (lf 1008895937332641822)) (node (node (lf 1155085) (lf 851995) (lf 1155085) (lf 1155085)) (lf 57730333745223) (lf 16577880247) (lf 10200743952)) (node (node (lf 118209782210711) (lf 1130537661385048152) (lf 118209782210711) (lf 118209782210711)) (lf 5839167571) (lf 3178809) (lf 7527082313574408159256)) (node (node (lf 10846928735012479320070) (lf 134150351650836) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 9224371956932425629850) (lf 3187075) (lf 7896125284738862252062))) (node (node (node (lf 4630585349) (lf 16845471756) (lf 4630585349) (lf 4630585349)) (lf 4094074909) (lf 15503777959) (lf 109955994992675)) (node (node (lf 9346855575561) (lf 1130534359360454692) (lf 9346855575561) (lf 9346855575561)) (lf 119310502125705) (lf 135256306548920) (lf 1008893184392282128)) (node (node (lf 84122774184073) (lf 675614717875765256) (lf 84122774184073) (lf 84122774184073)) (lf 48934106488855) (lf 3211591) (lf 7896125281440327368728)) (node (node (lf 128654337392778) (lf 101166076067876) (lf 128654337392778) (lf 128654337392778)) (lf 14967038111) (lf 4496818192) (lf 13422362688))) (node (node (node (lf 1543577607) (lf 1130522263658627092) (lf 1543577607) (lf 1543577607)) (lf 1663171) (lf 15906676941) (lf 963870381587324982)) (node (node (lf 46732801187861) (lf 1130522266074546232) (lf 46732801187861) (lf 46732801187861)) (lf 59928551710733) (lf 3514795) (lf 5637668880)) (node (node (lf 1286173) (lf 891787498379329544) (lf 1286173) (lf 1286173)) (lf 9076798002144061472918) (lf 3490139) (lf 7379508363183486566428)) (node (node (lf 9002857885867424759956) (lf 107764488110136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 876647) (lf 89620398735384) (lf 117653516058670))) (node (node (node (lf 13356032135) (lf 1130537656955863062) (lf 13356032135) (lf 13356032135)) (lf 98531217821732469624815622) (lf 9224480056519836713138) (lf 109962102210632)) (node (node (lf 47830836387863) (lf 972886381565771846) (lf 47830836387863) (lf 47830836387863)) (lf 13624729743) (lf 3359007) (lf 711652309645639704)) (node (node (lf 1335331) (lf 135249326424076) (lf 1335331) (lf 1335331)) (lf 1008925627905540248) (lf 3260777) (lf 10603888670)) (node (node (lf 9076653869361651826838) (lf 118760544075846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1876069) (lf 900827138327379996) (lf 918844280247222336)))) (node (node (node (node (lf 1204359) (lf 1130504670667014152) (lf 1204359) (lf 1204359)) (node (lf 2056381) (lf 17181802604) (lf 2056381) (lf 2056381)) (lf 7986815079) (lf 524323)) (node (node (lf 112710479093893) (lf 16846258284) (lf 112710479093893) (lf 112710479093893)) (lf 44535120437257) (lf 135805995245751) (lf 918817891967762448)) (node (node (lf 7896026205551489900678) (lf 1130537662727225452) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1089988771729391762) (lf 3391803) (lf 819738699360550936)) (node (node (lf 15503646887) (lf 140747421122580) (lf 15503646887) (lf 15503646887)) (lf 123160135041180) (lf 3416479) (lf 524334))) (node (node (node (lf 4630683653) (lf 1130538755796418572) (lf 4630683653) (lf 4630683653)) (lf 12819292319) (lf 1621353597059760200) (lf 900818886352986164)) (node (node (lf 1224988445433233416) (lf 1130511269750145062) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 972888033719779464) (lf 2056427) (lf 524304)) (node (node (lf 828746454143238280) (lf 9127460872) (lf 828746454143238280) (lf 828746454143238280)) (lf 119311441748167) (lf 3293515) (lf 86871887822876)) (node (node (lf 16308936883) (lf 134151425392676) (lf 16308936883) (lf 16308936883)) (lf 1585320401457315920) (lf 112163272884240) (lf 15033172032))) (node (node (node (lf 4764852231) (lf 10066550806) (lf 4764852231) (lf 4764852231)) (lf 97926681115941660810297348) (lf 7449927727) (lf 109964249595968)) (node (node (lf 86321931657349) (lf 1130537659237564472) (lf 86321931657349) (lf 86321931657349)) (lf 59928551661581) (lf 3293449) (lf 5829873772398985314328)) (node (node (lf 121506572181645) (lf 78074720927756) (lf 121506572181645) (lf 121506572181645)) (lf 48934106603545) (lf 3408225) (lf 900805692213428252)) (node (node (lf 1499191) (lf 12348883000) (lf 1499191) (lf 1499191)) (lf 106994141370981130044981282) (lf 900803493190197272) (lf 123151745450030))) (node (node (node (lf 9740205138888510980100) (lf 16845684774) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 13490512007) (lf 7852433461) (lf 1008916280780783688)) (node (node (lf 87421443301523) (lf 1130533262130511942) (lf 87421443301523) (lf 87421443301523)) (lf 130856783528134) (lf 3522847) (lf 10201071640)) (node (node (lf 417827) (lf 101164599672846) (lf 417827) (lf 417827)) (lf 1827037) (lf 3195245) (lf 86867056115742)) (node (node (lf 35737953558553) (lf 17181491270) (lf 35737953558553) (lf 35737953558553)) (lf 7047258149) (lf 10940039198) (lf 112155823800384)))) (node (node (node (node (lf 1335435) (lf 137997836746760) (lf 1335435) (lf 1335435)) (node (lf 1466539) (lf 882806687403638840) (lf 1466539) (lf 1466539)) (lf 7449927751) (lf 688195)) (node (node (lf 112160656171140) (lf 16846323828) (lf 112160656171140) (lf 112160656171140)) (lf 57730333810761) (lf 17249001689) (lf 85766202163216)) (node (node (lf 31337759301653) (lf 76974940848136) (lf 31337759301653) (lf 31337759301653)) (lf 64327403610133) (lf 3473729) (lf 83568521379864)) (node (node (lf 11208532105) (lf 882787995705966614) (lf 11208532105) (lf 11208532105)) (lf 6510338079) (lf 3359103) (lf 12080119860))) (node (node (node (lf 13221568645) (lf 137998239399950) (lf 13221568645) (lf 13221568645)) (lf 21475369020) (lf 7449976939) (lf 1008905283517022260)) (node (node (lf 10134659219) (lf 137999850209318) (lf 10134659219) (lf 10134659219)) (lf 12175328511995280900106) (lf 25636552798) (lf 14362001424)) (node (node (lf 972878684850667656) (lf 135249057988616) (lf 972878684850667656) (lf 972878684850667656)) (lf 119311441649815) (lf 3391829) (lf 7895918118056491204636)) (node (node (lf 64325255864357) (lf 107763280150566) (lf 64325255864357) (lf 64325255864357)) (lf 141302345490649) (lf 123158389325840) (lf 13690896460))) (node (node (node (lf 9597689991) (lf 1130504671606538262) (lf 9597689991) (lf 9597689991)) (lf 1026932878649893058) (lf 17248936173) (lf 5637693504)) (node (node (lf 6641530511650192507012) (lf 138001863278660) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 121509793800333) (lf 3162391) (lf 702645110390882328)) (node (node (lf 990895282651873420) (lf 91268860657676) (lf 990895282651873420) (lf 990895282651873420)) (lf 53332287332377) (lf 3539297) (lf 900805693018800156)) (node (node (lf 65424633258023) (lf 108864805060676) (lf 65424633258023) (lf 65424633258023)) (lf 1876131) (lf 89620398899224) (lf 900818886352961588))) (node (node (node (lf 110511187370119) (lf 13288128539) (lf 110511187370119) (lf 110511187370119)) (lf 1646665) (lf 134706416615604) (lf 117653516222531)) (node (node (lf 100615985504407) (lf 140754334302278) (lf 100615985504407) (lf 100615985504407)) (lf 130856783495310) (lf 3309861) (lf 117657945423896)) (node (node (lf 1466531) (lf 118756785979406) (lf 1466531) (lf 1466531)) (lf 1810587) (lf 3309935) (lf 819741997895434270)) (node (node (lf 101717107974297) (lf 15972810832) (lf 101717107974297) (lf 101717107974297)) (lf 7852564549) (lf 89620801388574) (lf 918844280784126024))))))
set_option maxRecDepth 524288 in
private def p16828 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf5a1bac55106e9152e2a583748a6f153c1ba45178a9a0dd215fc537057d083e28b820e89c301b42704ae180ba2b820ccc17b03312af60bc8abc962b0ff40c140c384a2030a552c05d15492a0e1258a8285bb092c16e4a73849629ca53ec06714f903160a580c488df12d423741af82fa06ba0acc14702b1056e0a3815a82c3051c0b0418b82f2062a130c24b04c1099e1258266888f12dc223427d849a09f218bc251062d05a60a4816882cf05240b34b13846612e212fc24b04bd15de215857694cb01bc53242638496098a588c41b15a52b5620c826b848a2b5413540f781ee0092569c29915a52c3e20d80550ae601f2089c2030225064e20d81731546064a586c37b05f92c2e01f82b294eb0ddc1bd82f88a0710642818a75157d14b60dd80e48a0705cc12285030a5a064c13781d706520452584c2c105d12c1e20c84c495a700dc5448a5b15a52c1603e8aa3954610e2581c3f508322ac2580c3b115ff0b0417b4a45872a291229fc5970a7d2b4e12183f515a52bf60bd81ac9503014421c8a8115f12bde1228af684af090c12b4ae982e6064a56fc17308362ba2554c173155206c456f4aa788322a9a57dc0af00ed2aae035817b03ca2aaa136c41904d92be6015812900f12bde197826e95eb0fd420a8436956b0fcc55f44d989b22ad421b4a81956a13622c8c2f3071d15de126806d068a09f22b1c43f08b20f5c2bd85910ac50e0e1ce8a8085ff16442bb42fb85f60e0c17f4af387fe0c8423c453183b6143c03e45158b4214541074519865e14c2271c51909c514c612284230a622bc60ec8ae095df04d401e80848a1701742858ae095db12540f6453380ba01f4285c5330a15099612582648a6314c4137458f870e0e0c1a344df8b1e137a575c1dd09152ba60ec819295cf0b0417e407d82e601f256dc43f089505ae0b58aae8a632b6c2984aa9883e09b2294c5910ac60f5a263c4c70a5110860b9805100fb1084554407b80f6000403e4ae589ce13c2571c02f06352b860b9842303252b7e2988adb032114ce28c8533154915ce2b9850a842707640e0850f04252b7620d81d904262a8c56b4adb8aa6142256cc2e101352b5e1f8843895ab10e454cca950ad10c6e12183ff0636095a1a7c24d055a2a621a6c34d07020d3a569c31d04ad2b462058a9a9483092c5204003809e03d4001807883c3078410945738a3215cc21a4acf957e014c26bc57100f207be2a984d683db07b410c81ee959b00ec5564a8b82e22a2a109c17304252b2e08a800f010915f60b981db03262a8c21d44e187d20f8c19f827c8427106c02c819283ab15f427041d183aa084c0e84ac982020ebc1a54a1d87520f1a08bc22d0f3d044e08b80170225264e50e89bb0386264a498c923127a070c4984ac7873e2a12562c2c105f1037e05f80de95870da4560c4c30791291600e809514892afe20c8438957b103c0c54abb810e026255cc0a90049066611b8198956f092c207818b01aa009404a8266956b14642b94ab380ba2ac621c84c5898a15a20c1c1710062060a557c08701592ab6043809a94a30524528838e955710b40cc43cb86ee0dec17b416b876205aa1e4c3cb06ee0f220afc14702bd2a860298aa09553076c0c94aa789a61316262852d04d92a96211826d848a09b219cc17b08520fb2061c0c306720c5a551ca3f0ad12a86122826d00ee2a7e296858f09a52a7646b81bd10a5163619185990a8316342a04a9b84960ac454cc03f04c916561f684b508da0e3a265c5950996155c1dc4a97845608f212ac24304a92a562c7852c952705c40c14a9180c20212235c4b508d52a3e12183f5052a0952546c3a9078511ae235838e951706f41fb803503092a261fa82990871143e0fd85030b1e143a04fc0bf01c1027604e800d013d290e11b8a42950b2a141dc4a8787762a1611f84f38ab6157429044cd829205aa0a8c4cd09e503a60a183b9063e0542071c0e3001e03a2541c04904c12a061dd8a67898214062cf855480e70fdc0c14005816a014c026800512fa299c4ff4005816a01cc02880050002270c4fd819b082a14044d94a7f882a10ea53ec08b015929de53b80ac94f701240724a79845a08fa288c4fb0a2129de00e811094eb163c2b445138afa144a280c3f70a010b7620382dd04bd29ce20382dd04cd16165388438898f131c2c24a7189f615aa131c40f0096098a27dc59109f529be02381c901c9140621c8573030613262648500811b05340464a6d872229a616082e489a313dc1dd84d10abd13be53484ee94d705ec0cc4a698b421552533c2f513d929960bd842f033115e62c485788a4f164429345458b421512531c4e70aad152651b8556899b13342a44a618a52154c27f4a5f800e00041fa825514bb10e452dc5270b2215aa286c50d0b1a1662267c4cf0b35296604b815e94af05f40bf822494ab1474273c59709cd294e525823a94a3030c0b54a4f849e09441c74a4d82860542525ca370a39292611a8a4781b20572522c15f02b608d40724a43829203fc0b54a418816099251fc58f0a0528f611d852389a2148a2b0c4c50ac20f5a51dc0bf004905b60a4816c9473061c0d64a378b2e165251ac51b146716842774a318b4a13d62ae84f48b3f16842cf44eb8b3e168428d44cf899e13aa0aec14702b928be0a1822b02a128b60a2839f02c5) (ReplayFast.packedGroup 6 0x1432002c02900090bae15282ea96b701445ad4ad9808a2b6215fc247057d084e08f821297f30e9425f4bc787222c225aac03916a90536021814c95c701b45e343ff85362b8a01bc03707fd2d7e0368b5e8a4b051c2924565881215925ecc40b17b116060378580957b012c55e4bf79466167c1d28bf5897e058c24080eb069516762ce8bf38a4629e25bec23309ce28dc5268b7d16252fc60658bef846629324a1c3a112852fb61ce83b897d70e6c1dc4b17821e2c5a5f4c3a301de058a280c3b90a0212fa5f3c4f307752f9607f823703cd024e3ab80930fdd2f265e482fc97c708cc0a94be184662f7e049815297932abc03482f68acb010c0c54257805e0fd42b2841907ea2afc017856b0ad2149c54a825706ae2f225eec02d07ee1592565c05115952f6e27d852c97b301241334bd7838606125eac05d15612cee59d818497a7069c0e74191954606425e8c1d9032505360a3814d0131154e02e85528d3b00e42018a928d171a2c34880cb0d391a2e06780cd0d15137e27c84df01e92f3e538807295e70fd412a45498a9212ea472c04911c9131e2638af295670e340a3837f029a027404c804505c52986090807a92130e940b248f3846612ea477ca35047923960a5814701c1107e146841e91c30fcc559442382460cbc21141838072100c530818291b7236c4798285053223ba46dc8db11ca0a3c47048f391e60a0c4844b67850a106455b4a6194c209525a0cb4116cd2f3612682f69797041424a81ea86e7011c1b94bc980a609ba19cc44306712f1e0a58149067e04425e2c41708712bc614a8af09787014c5e0c12d00f10f861f08450977b2ef458a4bbf85ae0a7412a4bbd89fe07bc0024ba5873e2e925ddc24d06012ee620c8aa0976f2cec039444d889a113c1f64bb584a209341a44bb3875e1254087834a821b0424086802497630e740a1851686e707241b94baf8496093c1714bad846e0ebc08784cc97570ebc080816897530b045d482e289bb13742af4ba9881629041328ba7812e05825d2c16509df13bc1dc4ba381b207421b9c40d03150b2e1b982cb06492e6e11a8b9a974301a413e4a8d86d62a325cfc4eb097d2e3e13d8ac48b332e3c2cc4b9d874a1302046c2c701192e6e06c815896fb031c5be4a8d87262a32236c46d062d2e661b583c8972f0e4c50e4b9588a609a41804b9387262e325c8c2c105c5081e1038140971f15041934b8d898628725c5c36b15812e26118847709712e1e0d981ce970b292c25c4b83880e099229bc5370b3506560ca81e68a87292c25d41c58462071425c44ed89da150a5c0c0d9039d2dfe13c83ec96fb11c40e74b7b818e0742286c0c91499071628681c4933b0e9c1b183c49287122425f4927933a250c02e805b124d250e4ce894300b224aa4cec04f00a2014c4ce442380a20a442118079153e09ba0c1c40303052d4e5a981bf0a210c6e01c8b5314c20c6a51dc0651475001603c800500f52de620d8b2e87ff0c841ff4b77805e15925bac1ef0ae22dce20d843896e300b426a8b6f89f601ca18ec02b05360c725aec40f16b914b6201852c96db0104125802504ce02540734b6b8a2607ea5b4c04504c12d8e0148b6296cf0fdc0c14b65881e012c1334b63963a01da5b0c02f00f12c760f78b1c95f700a40268afa96bf0cfc155858096bb012c132433b8052105405a84d900ed0cde19d8337071d2d6e0d88aca96b3157404c4b57823a01e2558c415156129060248a408b230bbc2c84b53837e2d4a5aac40304a92d4e2008184883f107c01480b515410b0e161844696a306cc0f545118a2207ea548c13315212d3e52e8254969b01640ec8ae89697017420d83f5050a2ac2295c039050a14ac0c24b49966e15aa5a3c3770695031607d80c48a5713ec2b58abe899300e4201831d037a14ac2648184863b0c7412b443b851e10ea5a2c41b16872a2c5a0c3f70b092cfe1d68ae6967b0fdc5458b3b89f615ac21a4b39875a0d1a59bc4fb03092c6e0ec8b1a966b036411a8b33872a0572598c4370ad613ec5494b2f87ee10e257cc41b156d14b601c852d03090bae0288af885cf0b9c1bd82ea965b009408380ac95e32bc40194b2b846e07aa57bc05b15ed2ca61dc85170aad2c9e35f835b0d1d0e061c0838705f92c96165854a95bf016456f4b23952a2a9221dcaa5152a10ea590c527163f15ac1e64b1d8ae20f3258dc3f503252ad61f98438806700cc55a43ff87fe095a58cc569147e2ba258bc23702cd10f60da80c4887715a41e6c43d079a10ea454c8a911560e3a582c3b102d12bc652d8ab6959f2adc1fa80370ad6149c12b4acb8836064255bc3f5086d2ad61698a8e95530e041c382f894b30b1c01245a187e210d22cbc3a9158916260888115046e0ec40b64581885e09f22bec0651595159e20d857c8acb0a4c567455d82f22ada2adc41b1609154e20f8aa88a630144298451980ba14622a8c28f156905c602e8af080e705c40394165828a0592292c39514b106060b88180830b05c40c241538286054a0b1c14502c5063e0b9818e84df0914137419182e60642138c24504e113de29284f689db149427644dd8a4a137229bc55d0a6d153e2ae855a857f154c15f45358b0214d226dc58109b5145e2cb8516841f165c10745398b2e14e22a5c5a10a9514ee2c4853a87af159c1eb454d8aca)) (q (ReplayFast.packedGroup 6 0x10644f7497d880e3012490c1f10479247e1168ac70d4502be490891f12ce02bc49b491f816202cc48f492192fa255c05a892093ab25fc4e2805513a913be1cf84ef02c5317e02c8bd09413036c0698ab8940f25a450289f914122714503893906770fc4028833a965b05e40cd8b2d18bd325e51a86cc87c709f41f18316982b101c22849d593f2278c4e289d5140a282c14a856694af08d40a38a57182a089264ac54f0775324e116823c96ff019402f813c835f08d40a383e7035e2dfa648c4f502c91b4e1af86d2854f0d8403a8309054d300e00a8c02976f0fdc5db4c8f803a005c0564c8d85ea0aca645c40b08fd3226202847e99070e5406b8c82990f08b40f98c8594a62e223b2c0c90ec9320e04b815a897708b425d4c8186220e3a246c48d06220d1a2cac42b0b2909060fc82410a19316e4d78c5b14992c3600f8019015902e60d880b888df0ddc5864315862a11ba63fc49f094a11ba51eca3d0981071623b80cd038931f65e48b08987308ac61c4765819a1d92267cc4f099e2e2251ec2330b46169c6388a3c837306e40f54c79807604f2638c23318e131de22482e698e3139c51b8a4d03822c4a62dc1c31625313e11780cf149930ce4fc8939016625fa5e9c0cb1245074e5e981d2983b0ec45274c1b802a002c04d4c0d874a058a021caad028212940214ba7813605825bdc47116f52e561398aa9875a2aa25c2c0431575042e085810700492dfe25a8c0c8087010402181d0967f0dec1638c10821f08240874ab3872a08d45d347c986260e3a3e1c23501ba30ca292c235028e0e5459a8525148a2acc5fe479d82f205fc0e6462985fa0bec1628b7e895b08dc62742c3810a06b2087c79d18f208d43148625095a06cc11b87b7170a0b0c53c81cf0f8e1c0428d80dd01aa167c2a283b118b62ae4075810b021e00943e482c707420d5c1878335172a1302256c6250c521e742568c790f5a1edc5c282c3045a29e460d851b0a3a167c51b89430f920ebc59f87c30976307453a8c76983b08d410c81cd16ca273c16889d2967f31941d782c1167e117c6384b3f875e0e5411a8b09012e02540868c1d01aa2ae40b4466b8142114c59f4589846e07a225ec2c7060112b63ce8b850b1208b453c851b0a3a167c51b84ad090212f422984bb0892119a2c4c6690cd631e453a858918870ec46214a75846a03740e8804302b116261d886690cd608d45c081cd039e011c06a8ab902da05a411b84ad09660d042c48c7b002a29d45628c10983b0ec40e881cf187a061c0db81b508b6307263dc06d022902360468024970b11c43db8a35845a2e120cac23703291e763db822d047e28d43ce4b85970a08fa63cc74b0f6e0b0c380822b047e14742738c6b0f8d31de0b684cd0152043263aca4b162531ce1d88ae698e3113413c82f698df0ec45214c6d845631ae0658a4c986f28d461b492581de2492634cab91609319e13a82fa98cb0c442468c6388f6307a518c3a514622e72630c3670699317e0d981e698bb164c2cf894298b72ae40b34c5984e6315e1d682f698ab00ec042438d875a0e32629c317071d03ce1d1894301e628c20cac10b0329314618f84b8989f125408781ea989b0b5425d4aa995520d22625c1f70479312610489dc988f08b425c479d8ee630dc3ce4c4589022fe2621c219036a2ae40b64c0f88a6303a620c367020204ea61fc3ad0b0130f623e818903a130ee23d84ae871b0e341a44c3998562f7a619c18703950b0e10582c2981f02845734a4780be019409c4a319462058a24bc17f1829123e2678be28587291c3ce822d047e147451b81b30586123c5c042c3845a08fc28d8a33186e1dcc116823f0a36167c0d9823717ca03fc0f58481085a12fc25e83a108a61f2424b82c2948f1e74116823f0a3a28dc6078a471866029c3b94c33845a08fc28d8a3312121dca523c235166a2e6c5238377097211c45c08ba3043230ca607c22d047e146c5198c0f0ee630de1d28c08981f08b411f851d09ce1eb460780c7149a1d2a60ecab915cd303e116823f0a3a28dc247851b0b3e250c0e887c902020d9c0d4813c81fb05a407bc0fd01ed2df66158a4c858708b453c874b0a3a139c51b8b7d181e293425c84bb042a1f0c063847108920b0c0e8818918392ae60558ab8986b11f41f64c3382da30c60218aac974f03745d34c2f955e002c5564c2d81aa03740124c2b94aa08fa614ca35047d309e51a8164984b020c075813c843f087c10a81cc984706242084bbb849e2eea610c4cd14a2045260fc1b708dd131e2638036983b189431483ec98371eb40fb870098330db42574c17858a111a60ac1b500492ace06a8024871b0e1c17b437f86fe0e3455982e898230574608815e9827010c55d4c118082026a120ca550481303e2738bdf0e9530360db82249817092c12682b29813029c0b24c078af213f25e6c24f1799301602282669807007408a41af811606ba600c481095d124e0c483ec891f11c425c445d891e124c1f6445b88b611741f64bff83662caa5fec23502b92f561d682fc86770a8c19d4b6d88162db25acc04b16b1095e142825697870a2c5ea4bc188362b5a5dec05117810a461488bc2956300c45de452b85162ac2201c4030a552c0e1428b02948b0034522455d809215725fdc3f317892f5e2008bd6970308d45c0450d845e) (ReplayFast.packedGroup 6 0x2740578227047104660538ba481bb09345ea827b14b1036e1c2838b05f902b61d68348811b118c02182fb049a0374104814101b204fc07e808d0aee12bc0da847b08fa072406d83ad15ce18a404e80af0159036e2c081ac811b04fc17d806d049a0e04237814101b2034c06d8c67057609cc08c846505be2d94133809d17b20f7c10f808c85bf0b0412c82e90132007c0448c1707da117463142c780da09f200ac0150016026212dc42f07d90376231820900860bec23780dd04b606d40f180af08ca02741608bd505c6160413bcb5d035906d649c89f9140a0a8c0da425b81ba010c17d824d08de082413f8c67057609cc0da827715ce096c12c839908ca2c2404c801f0112305c1f6847b095e12045cf837e84ef02740578b26836b30cc49c897f13f228141e6856d0ae214ec0f7830b15f60b2464d40dd80860bec104827701ba0b045ea8581035a11940da40dd8412010c17d823504ee06bc163842f04f210ac06e89d484ef11bc11a815f17fa01040a382fb049a319c15d827304ee157416f8a451132022a16fc26717b20f6c25781cd03661262163c46f02be0bec59f8c1b058b2f5413e420785c225f20f1c20703c503763fc80dd06ba0d641b0873081bb08b41ce81e301ba2a1a131c22b150d05a61ec827c81fb0ec402180fd08be0bf457382c502d212ac1314169808603f40b4845f07620bf41628ae705f60824228847d081212bc10c857702cd05a622f83b105fa0b145738169182a0aec131c4a508a2102418a416988be0ec417e82c515ce12ac2288407057503f61d88043076608242318ae705fa0e1c2498169093e129460f83b105fa0b1c17d8bbb04c622640d68a39031218a407e836e82d3010c1d8846315ce082424981af02d211c41d882fd058e0dec17d85b5013a0b7c11c416987620bec257857702d1124e1d882fd058a0e1c5dd8c670d2a0aec24f84a5183e16dc0bc84928d2b2d942db847b08fa0fb400882668b6f0ec418a45b5846a098c0d68a3903922e9a2d9c3e7073a32542d24525845a111e1ce8a8688230e745338bec87cf0e7425f437f94f21fe219dc2c705f10c560b68219843208440e6426394ca2c5c2c0404388c6010a10ac32d15a9078e3698694815716dc18185b4811730b40ae4043811602ac105846500860b0413181e3042a0d9c25281d1170a036c1738b0904ca0f2c1ec8ba0842b082c0a0813f01b62aec1738b0914820f2c2bb84ae83c708d41ca8ba91745010e04580ab08ca082c0d78043013a08e410a82268087082c06c8043173502b62d9835d0b7102ae04581e30582119410480ab0159098e5ae8afd18260b9a056c37f191e00341318067155e02b41738a4504ca038461e4263835a06d413140ab85820ec40558bcd05ee2264292826314ca2eb42c04263947206b455d8b5d05cd081e1b0835d0d31078e0458209035e02842328263185e08e418a81e3040d098e10483b1067608240d7826304710cee04e8aad046a2cfc3e18a3905ee06cc532426384c60c5606e8226861b0d7c3ff426384c6089a103c20706062e9435442f380a62c0a177c69306be1b3a16fc8951121098e184830719321fba11cc9ff126e259c4f089fb13fa00a416b829d082a2adc52d8af2818b0c4c06242278d76086e18186b8842b0c2418387b8840f2e9435541e386120c1c5d28788836f2d740e841b596ba2bf20d7c26304be2a0c20581d082170e745f340dd860e0c243ff835f0e49027e06e82608117119404583cb056a0ae4125835104120db41b2849f094a06bc08581af15762c245b2826703a206b41ec80e1013e019c53581b51656323a085c3cb014208d4085815f010e2ab424b82c101560bdc1cc8c97174a14043bf84890f0d06be0c3804903a1042e0d981cd033607b403281e281171194134824d05de0bcc034827504e60824085835106da0aac24f84a5040e299451c81ad02f206240458abb05ce0ecc0458397157602845d2833b036e32643b48ab9062a0fb425b844704363082045c497011602a460b8239035d081e252849f06a208240d981e302f6066c10f81cd03a2104460b8211044e08d406383ed03d631fc075830d040e0e741dc85550aae15142738335149a1d6a103c39d1509078e0f481ed046e29da085c20904e609d403482f3049a0aec0858207027e036c0f18a65023206b4054817901ed078e104813f14862cb45868a7d1556305c257847b1869042e104806905e60bbc126810b14ca28e40d6817903122d945328069049a078c25784710a4a2aec5038a350ff1078e1bf8a65049a120424c83e70b2a0b7c50387f9045a0e745cf823e821708240d98b2d02f6066c0f184af08f611f41f68447042a022c10d8a7d039607ac024810a83c706cc24d8aab03c607340e884cd046a012464780e0965b082451c81ad02f206245968c1707da117461d4b2d8436022c59647f9993a1c7c1ad87f8993b0d7c1a98720993702744b44c99873a325e1168a84835f06bc1f646ad8d1a0d7c3564501873a140206ec23501ba01140ac41b7836a08840db8c52840f0db41034497846a125c0e781cd02f230b257ec39505c522660bc8afc818b06d406243e187b20f82006c00d001602b244ac3030612325a448ca3510eb1b2c407c3070fdd04660a0813f01a6046219dc895113222144488875101e0cec4164c05940a))) (q (q (ReplayFast.packedGroup 6 0x74c42340658812104c2628ab4809701740918409000605c4212849d042e08840c582930812104c207804b017e04c413381d9120a241c2a983f3107e01940a041d985262c8c2b48ab51232107c5e0883505c2245a0b8c12300ba0a4c0298409082621e40b881d911c224720ecc40f096a11fc0e4885503a700ac09384d7079905c6149853280bb048c0d48879102a01740b881d316ba09fc24e85671055074e20481a910520fcc5ae805d04fe156c40f882b178610944134171835210ec4104123881e092c0d48879096e0e2c111838506fa05e409188151036165441581db02e2074c41084af0812104c0d48465157a0dcc41281bb101616840958b6b0add05c61c2840f02f2092c1be84b70716088c2ca81d30961048e204812302e222e447b805107c20b844758833054602d45b14171824621e4207824b096e0e2c111838506fa05e42ca81d302e211942584171918228544868051054a159a091c879000605c409181d385562d720c5c1d31579048e2048427070a103c0bc824b06fa12dc1c582230b2a01b41f884130316048c43b418b87e2102420988c71236244402882a5025a2b5c0c88571036207bc42082eb000a21540c5883682e30fc443c84090826000c45c812311fa109447c81710ad215c451f81ef16b620f4032845f11e20a9409682eb000a212c419818b810e2d620b8c40908261682091c573084101661528bbc805300a405a8076800706a425a821d0442079c0018817116a234442f80510836016446c81710316232455b857103b207bc46581d50856048c24c833d119d076620d80510ad215c451f8a9503de2b8413780f103a9062e0d4881711a205c402884b70716088c1c2837d02f2092c207859511962c1c0d4881711a205c40ec818b11ad076620d8ab483170e140bc824b06fa12dc1c58223081e16544658373109200ac211849d119d05c614e82931192232c215840880b306a40018817116a014442f88d103c2142451f81ef0ad2016413f829d16ba232202ccbfb11ae0dcc424802b16ad009e01483f1177d000e001802700b222fc43580510842048428481ef02e2239c0178079052e240a0b8c8bf02422af40dd853080b3000c0138059079a09fc151829d16ba237a02cc5690ade15c451f851303de108442e804f03ba04840fd81d503762af445b40278352208c40a880d03c228fc2b48059083606a42b3843504fe0fd40c54003844208740f381a9096a000c0138823102a2034415841b15be10ac51f8409093215a440c833d15122082013c24d096e0e2c25a8223070a0df40bc8027117e2174463804f024210ac2ca84090932103445b833d118a075445e817109a9009e0288027082610ac48a887115be04842848a3f03de15a40ea88e9086209fc5ae41d5853a2d82013c051049a12dc25a817908120fb41f7840d004e075414d8499067a076214dcbd110e1076620d805117a210e4430886f10d205c42b541d5804e12d4435891511ce244c0908499005e01e419e84d5121605c629383fe804f12d4013891511ce126414d833d1215009e25a82a5053a23a4471833d0931000e110821d03ce06a4013840900060e040b88293053a23720b8c1a909e6206a001c92702e2000c411881516362062001c1710006131a0b8c4b510d621c44318861070e1264194826f15322d9a001c1d90242000c0b88adf11e9000e25a85070a1207540f7800300f20ca4017849911d1131e45f885d117222dc09083f516ed009e0d489270826009c45f881510ba22e44638293084a230c26384d303de2a542b88af7156a22f424e88c4898f048414980790056211c1b988c507e614ac45d4027882606a44938027084a2454415887111fa0a4c56f81210a1228fc0f78569086301e455a802b123a0dcc42a40278352249c218802703b22034435886305262c1c26344f384fe06a4411828503172d7440c402788262ba451f8569004e06a447a88f914fe206c152845f11e1009e2098ae9147e15a428481ef0a0e144c1ec81a9098e009c0c588230516207a0c5c1a902420a4c0fd838103762af2013c1a9079a208c09081fb00f206ec013818a898f2034435886d052629fa249c88d053e221a22fc49f11fd1176215834509310abe441805d10ed04ce157833f026615f2204c4b7096a05e4125840f07d90e1e20c841b11710e0647a88e7050e208a1bfc1c1098d064620d819086f713cc11e436f872228721a4c39f150d0c5628e85210617139c51b854f01d22c4a17ec50f15c10b8e016807685bf0d4c5f542c587422e7c53c42918aae139c51b8be311e6023c63b427797de2b940b1423b83e608ea13acb8908ee166211cc2c505f5089e0168290843f051c52241b5806a2f5a0a0c05d0a0504fe306835b0b8503f607e87f106be1c6a07ec36106ba1c7a06ec33f058d034e52081ca818b15241dc408d811a19d41a98672815f10ac24c408d86b20d74340408981a60312021c3b300860234231846505f611bc09f808905822e445ea82ab06dd02260218463070202341d9846505f604fc24f84a5183e12ac126846f015e08d40af8bfd14ea1e7406a80dd06de09d4155809b0112305c61183ec815f010c04680fd06a20274057891f0d6d04fe021846308de0bec232808d09560db41b38581027e09dc5c8413f811a0db42318043095611bc23281af1492) (ReplayFast.packedGroup 6 0x93e148837e8157326412685551466053c2f5814706920dfc60e838501562f32126c0ab049a093c1dc839905ed0db6114836c86ff174c3018be90ccd0db60fc823c811b0ee41a8808c869302ac126824f18ad0d1605080ab049a0bea12ac39d04a90a46055824d049e0ec417b40af86a202bc148434189860f1a055c0ab064f074c0114319861e033413a42e5846e1332165c30f01960b2c2a542918ce60d7c2ec40ab81560c62111c2230cad02ae1728453052202ac18383090cd90b96172831988a60e0a172c24f0496118457e845305ca0c240a782910bdd0b960a785a8852309b4208420f841e093412589e1052227b2170c22b06910ade24e8365022207b2137c23701fe2d420f2cc4f09da0c9a011c1e504de06ec15b83dd0046004c1f4868708fe039416bc477131d096e1b6825a856f0adc2f08687019a0792167c9df12660a4c4f24287850e24ea15bc1e504df09bc343836d0cee0f741f481bb08fe11dc126824b13ce27cc1428a0e853708c4642428f94aa2932144c22d18950a0e2ab8a37171102361dc8c0b011909be057825b0ced095618383ba84a302bc60586568447196c129866083a7074c0a78b8d07262b0c2f741d987520e3a0e9c24d0496074c12881d911b62204140822284a309344418285112507660ec824f04a202bc1df83c1071d02be12680ae83b3074c12689f703b20a0c1118a0c83a7074c126824b10fa27ac4ef887b051209544f1414f829e092c13789e0829f053c137828f05230a144fd428f849a27b4137c14f041f0934125820f13be0a2c4f2420f85020a544f841d9849a092c4f5828113ed062e0ba8177041d053e0ec814f0d0e133c0f2414f8316053c111c885110e0954501414f9816053a0ecc18b0392088c0ec824b0521088e111826f0aae139c51b8be305ae23ca137c18b029e0ef4136c351181507660c581c90446155c0ec867a84b709341258083056d088e0c581d3849627820c5c14f0466302c0c581d306a20d941b4836d0d121784343830f044509561e083bf149d088e63580cb03f713a42a0832483a7302c1a881d303c207ea0e9cc0b06a2074c0fdc55717d9074e605824b09ce28dc5f188f3011e1124173867b17e20db42ee418b829e302c125818b03f6074c34382230aae139c51b8be311e6023c22482e70cf5088e1a88bec83a7074c33d41fb829e302c1a884cf03b2155c0fd8bed03c907ee1b48c0a83cb16fc087864283c308cc2738a37189a2f8a0edc39d098107261ce83ba829f053c339418b85a60b440e4414f83c219dc0ed814f0496062c4f1888d111607642ab83b9073207941cb8a4e83b3139c51b8bef06422c4a0c5c1e10cee076c0c5808d03b2168c1da824d04a212fc2408b3883c3076c56041d38722074a0edc1fb06a2076c33681e1029e050c01180130496088c339830f06d617640708bf10196130c2728995164a265a111c1fb06a2076c33681e1028619dc1dc855709ce28dc5f188f3059e145c187867283f70d440ed866d03c2050c33a83630cee0ee42ab84e7146e2fbc5f18b1311e60b3c28b83190ce507861d0867506c607820edc1db03cb074c1c881e1873a19da0edc24b03a60e4433b8291077107660c5835f011a155c2ec83bb07320e7c5da81010c0d074e127824b175e0b94224808f0393123c479418b946e139c5898bef063e19ca0c4c033052a29720c3c04d01660a8c03b4183809e00b4090807882e30eac1e2413185a6060a057c0af140a27e414589ee82470ff454940af815e27ec14789ec815f0a7c14489f080cb2bdc42f405780ae09b202ec05304d900ae029802b024e01e202cc04f02420752001c19b0005012e25b84b5049a096a023c341006f12d421681e50931009e40f829f1041000e0d3889310f2000c0d4804b004e205440c841b07ea00dc0008055101210d420d856b0a4e06a440f81a915e22a3c40382c9186100de0d48b4b1036106c25a80370ad228fc03e8ae91056075c22e403787ea106c21a4027804e0a4c1e6829300a62c1a013c04b10f2000c0bc8027116e014401b85670546237a01bc8dd096a23a40328345085615dc1f7849904fe075c0c94027853a2c840018879004e04c414e83f5006e07bc2b8843916e60f44462817106fe211a01bc00310f2009c098829d008e048c02c88c5006e211a02cc29d07ea12d4028819303aa075c093805d10960d04057404787ea00bc14e800310f2009c0988179008e02fc0b8805100b2064c0ea81d7023603940c48883096e0e2c111838506fa093463d8595067e24420b8c0bf008e12dc1c58223070a0df40bc88b9118a231c12683ff0aee165445e836d03120392098c29d07ea08741108481082e07a421c856b0ad2149c51f84211172231403683ff006e22f4423833f017e04c408a4027853a0fd401784b7096a10340b88417087215ac2b485710a4e28fc0f7825508420b2423f81870392114442388c1024e009c03c8831009a2ab441d4171881a0a741fa84b7071612d4111838506fa05e40b8824d07da165420984390ae207bc09181c908fd05c614e83f5005e22e447e8b730ae207bc02c849d11e1048e463885500a2049c0ea4065896e0e2c111838506fa23a446e824d0b29012e091804b04d206a415c8b5c80bb04b4093884e8097048c02e829300a6103c43c84b500960194462847f0392)) (q (ReplayFast.packedGroup 6 0xd3c4d841df87ea01445ba81d482db021c020801282bf05b4108815e838b017c57741b1806a10dc567856b019a2cda032c443084e0192059ca01130a02cc49f419797c623cc0478449178d0646187839b0669004e0098a3a8117004c045414f8026125a09bc013141104ce0098a5681ef004c07b410d802631a206dc01308b5034e0098c42818b004c55c40c180260ce2057c013021901a6009844c80cb004c1f6402580260092025c41b00a20fdc016804b15d2019403c81f516922dca032c3f709b1012e20d83f71545011e5b88172806f02cc550400d801a229424f8065008e02bc4498037001a229443b84a5044208740f48879113e012c4438069054620440998aef10b2084c4214065815e224c01b800d114a129412d849f10ee21e441c8b0f1145011e01b800d112602bc4528047000621dc439887910720fdc02a855b00c9011e05780370006011c0d64065893e228a02ec39d0189011e02f80af112600dc0068003042e088457781cb10ee21cc43c884308362a2c0de84fb0fbe15ac55a8a34806f068c05780c100ca2294449800d006e12940e080d3008e0172069c0030442085c0e5813710b21c34408811d10850176001805d119622ac47d88fd109606445fd405d84b6000c55f856b0ad213ec54a805d1026205c545880a81832294057800d0006085c11081a3018212940e640c1914a02bc449800d0182129401b8003110621cc43e81c50805030601b821d0442012413283d9018229ec00b80bf14d6127c0f540c18006046c441887317ba2042032c0af1126003401b804b91060a2c4434037843a0884217858101ba0cf40f58a64804f00fc130400d801a053c0bd80af0096004c032800d004e053c0bd8893015e000c25b838b096a0e141be8389018222a420c80370376034c21683ed07de2afc2b48a9515ee2aac42d40d3896a322c2574037829e019406083890716000c1c2837d115200dc057800d004e085c11080db09020d1c3f280d3095d036e009814f00ca03041c4838b00060e141be88a9006e224c013817b096e12d4459842d07da0fbc56a403780060ca4196832f116600dc42d40c1802602bc449814f001a009c0bd8003096e12d410b838504420e241fb80c1081629041f681cb082610b421c83470ad613ec06d87e5030a065c01a87db0912215206dc01311260fdc057814f004e12d425b817b001a030420583ed148210b403280db042a232c0de884a81b706c446c40c1815e224c1fb814f00ca003401380db03be070420c8abf009215a42b88a9503de2bdc43c81bf044e21bc414806b0181036e0018221042e02bc0e680270f4101960068027112602bc00188ad119e0fdc03288f1157e15ac27d8a8b109e2904136818080cb02bc006814f02f6012e025858108160a42006c027112600344718b1f0006092c456400d804e224c05788a5001a094443e80db119610641fb8257157e2b4c40b856b0ad2212401e8a9500c9036e1fb831b01b6093412b88fb0496088a126c3f71036093455f40db81b6220a111c56b178a126c47e40db89920c6c1fb84b50832100c55f81bb0ad615a454a8af701b6214c24d847f080a088a06dc859007b02fc097803d17b50036128814f004e224c05788a502f6012c15083cd0ad615c427d81ef1516068c0378581085e118c06d8a6b001a206409681830df20414430400d843a08841c48bb317960034647852d10850a861f788c90072119423188d3119a23541688415169d088e4288855082e088a013c893004e053a148c4af092a2992013c1a3004d06465388a8a829f02bc00181ad06fa0e2c4528465032202bc4498493029e0a4417482e304c20a82171c03f05410a4610b837d0076057455d414f829e0a420c8c8a51126124c231800310e621dc44d883907ee0642150c88d10ee210c588887c8523216443b887915ba225a136c8cf037e243a0e2c1c510f1077e47d81bf119507160df889e8383000c0e288a71162070442241c5953a06fc0e188488363000c45981bd10a905ce02882e2815f229444980af094e096a057c1b1114a0684148889310ee000c0578b730ad613ec250826d116502be44981a1052221dc05781c5064e224c0d08877083605cc27d82f70a5107160d08291054221dc0ef81f1041a08242eb8637038a19c2193c48505410bde45281a108c60a4444981b110ee106c00184390ad228fc565845504da22ba150c1b111260a4445281a108c6000c15088af11860fdc0288192854306c44498291114a000c193805105ee0a8425088b2864f068443b42f7882a000c0288ae9147e15a45fd82a1094e22c2150c3f7032506c60d58810832306c402a81908523229414884ab1206242c15081ab10450a4645284ab0356009a136c02d00e5096e00183f707e622c2013c02705460a944804251800621ca127caf5049b15ac125c4fb0d39088e1fd80391661083e54c855083a70fdc59d414f807a0184060c12f010902be2b58b7281570304528821102b902361158c2b02a5008e61b8a7880371fe43fd87fd06ae1c8a009c0130aaa074c011839d06920232009c1d3004628cc00d820f0522004c12d860680370e741a2816480270c9c009826d015d004e0a7801b0026092c64c85d30bd616c412685550aae28cc51b80ab04a20e543308b890c66093c1b280850cae088c03a80431299) (ReplayFast.packedGroup 6 0x272c5a289da83cf284414f8a00838b0a8c50040838af2160a01bc28d006d011e023896f008a020c49f81e704fe0a7c50581ab15a22a440e2821313b5079e02f804508360fdc21b856b0ad213ec51f8b2313ea0ab404281ab13b62a2c5a6824a8107011c4b7808715b2285401682a3179e2f02023c083127e0a8c05a80468107106c1fb805f03ce27d414582910562282c04181ab13b614645a1899b132202fc0a04291807e02140d589db0522282c5688a9115de084e50d899b04262642148c41b0a322d0c12541e7807e017c20d83f705ea0ab450c808503ce06ac50a89db080e2a6c505829f1686317c125c991025e266a112c2f51309086620a8295156e15ac29383f501ca2d5401789b9035224fa0f5c991007a15aa0f4c16d13210456007800b0229079e16a83fd162a301c56d40e781ce14320f2c39d147907461158a8483230d4c0c841cb801e092a02bc28b00ad022e11a808a81a705fc06941c786f60ee20e1c179046a06f42f240b184560e7c170823f0162309a021c043021d07061178bde82ab08cc5be81c31469039e2738557044d01f61988bf8803f17940aa801f0c7208ac5be8a35063e326200fc0210022039c267801f0482177a00fc4cf02f605fc106807d18e207cc27885570c96007c5f2867d0c122fac1ac8a2d06a23094337407d845608f4115817900fa14720aac0df0bca18fc267868280e701cc28e40df8bca05540f880df02f206f651a847103a2031c0cbcbef0327139c28e8a7882ab037c10480df0bca08ac0bc815516f607920c7c22d14a612e20bec51b047d055663a823c829f0d7c1dc413f8c32171c0fb861482770e7c60440e5852a2d3a06fcb8b07be004401083eb01be11fc072813b0b8e033430e413b931e11dc30e40df81be16aa082c17b003200840bf81110b12045206fcac307be00445c58265004203941f5847f00320214261817901be041403a89930b9504160bc8933124624c449e83210c71037e008802101ca0f7c1f5847f0baa18d433780cd05ad026e1c983c680fb139c51b8c7118b501ce2738a37032d015610184ae80632e24525836c803f0414576400182f6004400c817f02f2007c0eb803104060154238807300fa026c0f380df029e074404c812f12ba257c042827f080225ac1e681930ad6000459b40df80fa184a04dc07d00aa11c410181790432184a03ec07300aa080c0188011004205e40dd807d0106037c04d813b04220394099413b82f605fc24a81e8813705e4018820300aa037c039807d08e2020c00881bb0042039400f801101360b0404c8395028e05ec00c802107d605fc0e081330422079c08883b118a5037e4ae81bf12c101f6101817b02fe01cc0088019010a2f9402a8179161a01f42fb80a70c2101f64bb81bf12e501ce101889880ab080c0bd8179035a0154018820302aa0f941ef817b002200641f5801f010a01f4039813b15da290413e80df0132036423f40df92be25844b4896512b625ac4b182990a3101ce02a80110032021408d81d70062080c06f823704220f940bf8179025e04140e5827d00e604cc4b0895912ca25740de82fc8267004400f80991666026a039cb0d02f605e44de89ad12ea01cc4c3407d82f6004424e8a9103d90156101815501be08dc0bd80190042226404182b701be080c0eb82371132020c13f8b0d02f605e402a89bd135a27144e3897502560f344c3856902662a5415680571381015606f820303ae08dc44c827f161a01f415680550a1627c202ac41b079a15a451f8ae115d201544bd407d83ae00c410180df046e2b0c44c808304fe2c34008801f00fa106c1e68569147e2ba402a895712f2026c1648a5e80fb0044010817903ae275c50289b513022794150805517b6141403e818f1422029c24a813f0c1d04ce13f817d00aa04cc159417d82f600440108179135a271c4df8bdb163d04ce0bc841b15d228fc2b48437165e07aa039c1bd00e5037e0aa8203006205ec008817d02fe007c0eb81e903ce04cc04c882f105a08944b0817912ba004424e8969113225ac0958959038e04bc06f412b837a2a2c0958510826705ec101817f03ce0f7c008817d00320fac00f81d711320a44099847e8543275c50289b513ca13244c6429182f6004400c8179003e0df410b887310ee224c0ae8c1107ee106c09782c9010a09fc0c98a5f055e0ab443e4155803e00441018019006225b404c889f02f627240bc89b713b222740be817f03ae0a4411b8be51132283c11280850836055413f8b43131d0a460bd89c902f226dc586898300aa283c1fb841b163210d2039c5fb014e18aa018c2030522184401882370bee2c340538976806305ec14889bd02f226bc0bf81d703d2079c01884f909f628fc2b58ae113a215dc13f8b7913ad00c6018807313ad0a460f8817b02fe0a445f285f70c32008c308429183e205ec008801902f20b0c2e381f102f605fc308861915861894150829103d10a8611b80230bed0a4624084950c420d6c280428f817613741dd41ff91de058a0e7c1b303fe073a136cc291811096e18483bc84af03bc1ad84ee84a32aa417d80eb08a628c2126c4dd0175092e00e8017029d089e1ad8bea844708b42a1823e84430e742658b88842b082c09d41e584560a3c54b4081819e079203fc08100fe00920fac495020a31820f5c3ef07ea)))) (q (q (q (ReplayFast.packedGroup 6 0xfe41ce84c107ce107421f8adb08d215d417f85610ad6091c1248433111e152a008c0111726037a008cb8b00562b0401a85ff0b9e004400c802115860d8c04286530cc6044403a8924806b00d41c9802e806b2e2c01585e70b9e004400c802115860214329807501c22f4c32e4033846a03640998b9a805f0eac1a0402b8b5a16e4116823f0a3a28dc0bf8179171228d42d584710412070c0e6402989862672002ca11000a27a40148295140100a65088b1d0066276c002803500560ad450089e9127e00bc50883f5030e01644c2899b005201444e5817b0072066c50c89b9082a0864169843712de15ac0b684fb15162642014c02b000a00d415a82bb127e00cc4ed89e9142201644cd833f005e28040c3898500f200a408d812712de04140f44033800a00d450089e9127e00bc5088037007a011c2b585710a4e07bc579803300ee0b244b780410165011e002803713d22adc5084039809a089201ac00513d228441fa8047142a2804168804b01ca00e401a404b9422106c05e4047808e118450c4047800a27a40d489b9049e2842015ca11079a012c4fa8047000a27a4015893f005e28442b585710a4e07bc57982c9009e25bc5008187130a0bd450c8415008300144f48a1107ea00f46188aad03aa26e402081b11321013e508800513d215ac29380331401012e00289e9005624fc1798a10808f00ac49f8a11000a27a4025804705e627d2025cb1d1421011e50089db000a27a4015893f005e28441fa818700b226144cd82f51432105421c81890ad625bc293804714160c745de8991139605ec0b64047805624fc508800513d20cfc06e858107ca272c0b681df024e264201ec051025500de1258a108057284401b89f5083200ac4e5800513d2067c0d289b913b600f45b38b4303d500f64cd805b1422001458189e8806f00dc01589cb0b02284445088a3033e06944dc89db007a25bc0238a1905da0cdc58f800513d200e450883f509f62a2c0c28991037604d40ab80e2808f2844002824f13d100f600289e90262280201bca0b000a27a401589cb033e26e40d289db099226445088c3f0b0200dc01e8b1e806f00144f48a0b033e26e40d289db0636286c508803907ea0d2c18880370ad613ec0918185142a06ec6444037879a2842015c02b006b06a44dc402b942200d42b5802a806b284400289e900722dba015c00515f227a2002ca11009626e4002893f006a28041588a0b04fe00dc4fa84190056013c2b48a9515ee015c4cd8985008e272c0bd816d168225ba027c04b13720fdc01a827f006e2afc4fa404b805601bc01a827f006e27d420c8005127e0ac4505804b1336083c57b404b800a24fc025819f1395012e002893f006a00ac05f812f14de286c1f9806104fe00dc0a089f4806f001449f82ad006a2842002ca110096272c00289f5006a09fc0388a01006e26e4027819d00ce01ac4ed89850166266c02b8a9f14c100de02589cb000a27d420c802d006e2614033804e8097012c109805303de15c420d803504fe2cba029c03504fe01c402989b902e6280402380b280a7069c025c41b006a09fc01589db009626e40bc80b500a625bc1b98a1b07e62ad462f856913362a540b6827f00e202cc552807b13ea04b41558a0a816b106c01a827f005607bc2b88ab500df0dcc50d405380a209fc14c400580de0012027c00513ea10640bd803504fe00ac450804f143210a40cd89b9005a280401b898500a602d44b7816d02d606645574053805a2ee2027c00513ea014c500852b083e0fc44b78207142900160bd803504fe00ac1558a0b1402013c50c8415033626e40168b2f0ae207bc0c389850342276c0968183000a266c0b6896e809f0a4401a82ab141605ec13f802b00922284096819b137229941fb802d03ae2d4c50d8bd9009e285455883cd12de15ac2b884fb03de06140c181bb133602fc5b6404f8816030453982db05e211aa01ac02b1482286c01a83f300922a0c5ae8b83059226e450a81bf030213f427d85790ad6112c1e78434806b068c4ed802b1482286c1f98049006a013c4e581a5127e00b45418b830592285409184fd09f615e42b5844b079e10da027c9db006a00ac5208a1b07e606ac49f802d179e2dca01ac1ab038a24fa015c04f036a27d401a89db025228444c8827f056224fc029802a836b04a4155804f809e068e5ae89b8809f013c01a89db14222cf44c840bd8346272a027c03513b604a450889910832106c4fa89cb0556066c5af8581034626e44cd8329127e2994545804f023a02f40eb84de806b2844125812b1322069c4dc81e7035624fc0288035008a25bc14f81b514350a7e2548128836b06d427f81ef053300a45004035834e26e450881e7035624fc1fb8991006a286c2c281b4806b28444c880350252102c13282ab140227d402380371309079e0f381ab127d079e0e28a10825304a44ed8213142204a44ed824b1416079c49f82a513220fdc14c8a8113950a6609482918342276a125c41b025706844e54129825227d45088a0b03ce24fc1528991049626e4025812b1396075c532424b9422282c0f3893f054a26440cd89cb163a0baa094c9911416079c49f8a11054a014c09489db00572a9c01541299422264450581e7127e04a4109c1a7137104a60948bdc83cf282c0d489b903ce28444c881a30356) (ReplayFast.packedGroup 6 0x2cd41ce8255088e12fc18484810416306440040ab845a08fc3a4822d015502de3bd84770f2102ce15f80b6806f0ec4641839500262c1401b815e814f2f84273855704a9026e04c80b2810b1bfc04d80850085001e2258579000d026e3da86bf014e064c04d4007800e153205bc00707ad02d60038528814f010c3da86bf098602e456180b50f3608b453c87710f7a147428f80a700ea28dc26d80b6817301ac3a440b78176313405b40b58fa6008c3c740b3978e2e0c53640b186d212ca019c47b08fa00ca034c0cb04ed010e02186bf0ffa1cd408787ed00622012021c0690d7e02c40598721045a29e4111851b0a3a1484224859f146e153c1ce844704aa1304184872f08a62c0439483950e622e445c482ad08ce010c38940b38f6a32641af87c481631d2411987b514f202ae1ce83150f89026e5f087c080d31afc03487930ffa008c3ec408395b6020c23c4011845a004204bc0b1011901a635f807900d1021e1af87d480f31e6c01187b480d30e743c386f1045a2a141af8790808f130c0234037812a00da027c20d1831002600383a5045208fc28d859f098212fc20e8a35044611cc23a8562800f013c1ce80070492091c5d885570776050c59483510b4601a42d783090caa019c0044069809e001c124824717621474115823e80af09cc1608c56806b034401a4007800e013e02b8626800f001c03c804f0bda0d742f9404f800e01e402780870be9013e003806900f20d44139804f0bc60404038408786a617ca034c0070b8201e41af85f280c309ec02d404f873a0514034804f01d6168c622834c80b7025404b8020800f01e4003862306a6187a004c66506a6197a003c09b00f20d44003835d001204045d680b300b609cc31b8655190e192202dc39d04920914123834d090212fc2d1887f0a2d00ee0438139148e00ec010400986ba0d440048a4906ee0de42fc839d0492091c0a285170b4613c45fa4009873a002412482470c6e18145c481450a6d00261ce80090b262e242fe827300b500261248245048e02aa003c09b016a197c08d8329073a00240038249048e08b405c860b028a01a4030854b0a2e162c28d85a309c608f425f81dd01e902e61ce8bad0166193431d81f3047a14842a783bb061216ea05ac0b500f101861248247028a145c030409b80f20d442e4836106be026c33840b58ce20d4404dc39d0492091c04d85170b46019e25f84c10902114c033409b848a026a055c54b013709cc43f407f891a0acc12c8032802702a40094079815601fc31180b5017201e404d85c480f302e45d685cd0ba20e741248245048e2ca42808079111221fc0ee833f10ad02e61ce8249048e2ca41b38888816b188c1ce8243049209141238b290772156429a8c990b5e0a9c32a836504e623b2059c10106ce036410a40af8626042406a843c81370e7c04d40ab80fe186c1cd8c96813f2fcc2af407f80ae16f402b868500ae01fc0878640813709241238145165101e611681c680df08a40fc81c680af130c03c80571732174202bc0790116199402b85e9013e2b0c32a835500dd015e04f808b00f21994561865506aa090c12480ab00ae151c29f832480af022c03c86650742027c561865506aa09241228057066a180407580f10756026a055c393013e01e406380cd17fa18c204fc0790cbd026e172864681170d8c560407b87c60e3a03cc07b15820d4404284c306d6176c33c8079172e17c2042c4c306dd01fe1218249171211dc2c6407b95820dac03d400b84c2097c005816880f701ec1a884c305922b0c121807f0b8a182c03c80310bc617f404f89ea80ff0b241d58a03078e27ac16e8b69142e0b544b8407b80f60dac2e4407b86c60d4403d83a5028a090c12482470cfe01e42a580690bea146c29e80ed06da0c8c192864f0c7a11c4063823504022e1a03dc3a300ae05445f440798486092406581fb18d901de0d984ac80e309cc056838d15520c441898c8d00660974016406f8486092406581fb17e101ae1d5809a80d30514124824706ea13dc0b1406784e6163c62c406587260f0a030c3d507a6168c278851d17f2058c575823c80b705141248247074a094428b80a109e2242202cc27304a1015e124824501de0cd2029c1b303fa1f0c0ca802080a3095453181c0809f091c1248516809b0d7c5c482750b360dc42a7814e80270ec41608395005a013410e8217099a004c0ae404d828e02ac1c7404b89121402023c36b02e10006000807e8083000403240138002004a01ec001011500e60008136806f000407b403580020432019c00101b500b600080c4805700040574025800201a2010c0010049007e0ac815b04220ddc2664019860e111a008c39f04d9000630c801102f226ec0bd89cd000217940aa801f005a07c40de4001805600040088019004100b64ee81ab1282284c016841b03a500863098033027e312200cc02b000200440bc89bb02f6273400c89dd0356184430a8941142606340168bb6803306fc51a401180220064334802b021e000431f865103e60a6c3414019805600641ce846300420c1c18486590ca60b0462c865d0cc60d4c1dc85550b3e250c000864480431194231817b02f227ec4fe89ff138626cc1dd841b07ee10d42ac856b09b613ec3168b15017100661168447005605bc183830914f228d4111851b0b3e)) (q (ReplayFast.packedGroup 6 0x104559802d00f20d6c00c841108a62acc0098c728083006434f804b00ae1d5c07e80750612104406d84530081012e1d8875b06b6012c113850108221d542aa848108a608042a28bff15fe03ac13481910eb100b663280af075e00b2003c037000e006434980a70df5001e03b82c9028601e411980ad17d61044280805d0aae115422b8483000d02b61ad83530df901de01b839d059201dc02b80ad0dea04443d540ad84660e740a180fd082214041dc805d08aa115c2428557000f28dc0c584b907f2001a043c0ad06b6021a056c70706a61c22046c22b011a088c16a8a868107082c23783cb159a2ab45328a3880c32e0453a80d2808732640218524809f1ac4105839d146a088c53c852508e20fe428d83090b3e13041f3843f090210742348459183215ec31780b480870c1c1a9822d073608fc51a82230a36167c1fc82c50982120c0414037806e04a4359403780c2013c08b823f0a42153c28d859f008600dc63782550fba0e742608c990a4a250c2298351061201e43f181010219013e08b823f0a42153c28e84e70a36167c0218117009e28d41ce80e90f49013e51a852507ce11c41848481009e1d3a030c04300c201e4105822d047e146c290859f0a9e250c1f382df090209bc3d54061873a04041b3822d047e146c290859f0a9e13041f3825508a6120456480e107122a1c18480b90f7200e663283670202082c0a480d518e6009401c80ad18f22c22020c0a118e500b6016806115ce2b1422780408087042409680ed0d22027c1d9807700860b7c34c40ed845a0ecc53c851b0a42167c2a780ed04aa111c38783090e1a015c02182df0e2103b651a8471076601dc021839b01da0ee2096c109076629e4290854f044e2eb402140ed81da0f9a084c109025304a40f88a35193211c41a88a790a36167c60083e6825308b411e818f0a361484238859f0a9e0f9c5f680ed89020d44076410b86c2096a030c395075e0b040168b0900c20be2084c3b302121c2c53c80190a42153c113804300ae04c43ed4109821207dc3794109845a08f4290854f0de60e740a787a48207015c38640f981f206e2066ca330b3e0eb408140b182ea05dc28a408188ee0202014c6fb0e0200a4261806b15861bdc37e86f90db208b4267825314061bcc4f581e1035e1474490402989861bdc371822d0b3a12ec623847107522e5c37e86d901621bfc1b1802906f22fdc2728be3145e0b5418f8a2881631bf426786f3028a0e94079830f0dea080405881af0df2094c4f082cd189a152c2728be2819303243a880cd0ec5032606480cb0fd1012e1ad804a8033006402c810700f1006600c87b080a71394274854102860b2a00cc0530032014c02c86bf020f0d6c64c40538212042c02c80790d6e09542aa859f12861ea4100825706b61da412a85550b3e250c3d485450a0210442408bff01d6041c22983b103661ecc0c882690f86014c01684bc8217016403c879f025a1eca084c6b7014e1d0205dc1c9060e1a8a052c12906c20d7c3e8405981760164052812f02660ca45f684110a02155c2af841d146e148c62384bb05120fe4234848b0212161a052c0a5017601641b2812f073a019c2d285a709ea153c2918bed029e042c3c640a580b202940158133193202ea052c0a500b200ac39283090d2d04ce1b0830c82630d8464c412f8df6016616480588163130c058402f872200ba096c357063104ae1168ac680b301640528125860e086a02cc0a5060e0d940158125073e0162092c39d017216942a786ad17d9016605c80590b4a0284648410b9926049451640bb814a02ec06886cd014a02ec1818874817709fc052832904e60d9408582b9056604ac1f7812d060e1fdc1af80ba825b0d9413982b9056604ac1f782ef06ca09cc13f83290175042e38e83070d2502ee4f78c0504d62812052c5250f2e149405280850d6d02963b48bad01760294085812c80570d9401540bb8dee1adc3d980a5009a01dc3cf402b84e600aa052c525075a0ca430b86f70f521ec43cb839d04aa16cc1c185550aae156420e848508a611542cf85390a6a02e43d7807506c20a3c05080a50f66094c05d82a904d209c4180852f057a02d41f882d8825b1a3c14486b4805700ac15c412b807e099a094c70706ba1c12093c38b18b20032091c2330b460c2c2d24111829e298c5f8402b961600aa086c2730719015e1b2805680ff0c1c0424057875a09cc03f805682130bfc56d402b84e60eb4038802b01520cea082ca330b3e040e4848c0f173903ee3c5835f0dd503de16780f7050a0a1a07bc9f1053a24d207ac14b0f9103c634586a10d32032436240ed841212ba072c1e3193101de100807681c709cc0fa40e186f22d1a06fc4530821036e12683bc815b00b418985910159035613c849106990136066804c81a30c2440740c58b4a02e2060c59d171102fe1148a86817b08a411d40218206008205dc253054d02e61b28066803308b400c40b784f60d32010c0fb004102ae2c9835101fa167c03340358202083401a8c40810b0e7c268813a802f005c13e407980f22e2c042407980f21ed435f810f0fda29e428e8a371712201203cc7b5045a021435f80ab146a08fc1ce8079017602e405b40bb8e7e0c543c840ab8d7e02ac53c85210a9e00dc12a87c0817328d42388a790a42153c28d859f045a) (ReplayFast.packedGroup 6 0x148c1b6804d0f65004e000811b073a0044003801900f2004c01581e2803300440008007073a0d6c009c11b00de0202000c013073a004400380010462006403c801b047e02fc28d8c99146a0c242cf835108ee019c393401b873a1c7c5c480ab044100660088007012a000438f808d0e320b1464c8a3509020d442388054802700440008693002601e401580e4802700440008089000d0046008801300720004372804d0eed004e00080710032004401a839d006e006c0098079009600ca009c0a70026008201bc68d0d4a09043534035800201c400c80110e761b5c39c80310e7900ce020876880431ba407387788037002437680510dcd004e0a1839b14f20b140e880430a3a120c243832b03ca2ec422a8012803300440a3800100320e5400d80790022015c027806101bd006e00880828033002403e4013946e139c1198be3162623cc0c58034802300cc009801100321d3404b8020803300e4000804d099e1b6a008c01300660e7c09d8119010a13c427a83510612169400c800100e2006c03c80110079006e1d982570dbe1c44008801a806b02441fc80b2803328dc1a9835f003200040438b890db900ce0098033006e1e6401c82c9006a01e45c480cd0b2500de0098033072a051c1cf813b09ea16942608453000201c401b803b00f2013e16083ad024e3204027403d80ce1fc201dc01104ae1c7a01bc001027628cc2aa84f1146e0e7c16f814f006e01e45c481028067002402c8079006600e4000803a8067016403c800100ed004e03f800100661afc01e801280670004019825700ba022604a869880ff000402c8079001201c434c80950d2101de004807f00ee046201ac39f028a0d4c1878501174a10445948487014600d202ec05d0d210206349804d0d9d01f600086e280b3000402c405d84ae1a9200dc32900361c7c18780808077025438340218072133c3e6401f80721f2a00cc1bb0041002608d80188003007c004800100661ec43b4879f073e1adc18383bb0aae28dc01d401f80ba0e7c004822d00fa022400f807906ce023c04f83bb060e049407186b4811f0e7c0f980bd03fe146c29080eb1466153c0b283bb01422e54092401f80ba08b41cf809f0772007c0be408980661acc03f803880fb00cc3d1859d17121efa02ec39d001200043b686a3060e00cc05f876680130024019879f00ba164c01d405d801200043b486b7073a28cc604879680772e243d940358882116415f857e8013000401a809f00760e7c116826d028a08fc28d80b1001200e201dc76f05be2fb403c805700b900d635e803301821aca00fca330b3e01f46064001800200d400f8078806b00d40038c6f0f6602343d54035811201e4000801f975604041b38035001e035c01d801e8113025400340018112023c0008007045e02943d980a9873a08fc28d8263150a167c184835100ce1eea000c0890f66023c044822b00f20e6c00380a5011a1eac11f80ff046e081428d819704c62a140b3859f018e0c241a880a907ce04f43dd848101f20002052c0890d79023e3a380898112133c0034089811e001c044822106ba00ac3ab4089800e0224110409585060b7a047c0c1000d02364a184eb017902261a98078806700cc0dd8021000e020e3b480830edd00ce0dd8021011a0d4c19480330112008c35e408d837600cc08c8c990d6d02263d983530f69021e11984e7146e31445264071837601c203bc3530e5901c603b8071004200e4043801102560d4c34c408780ee01c401080070dde020e116839b06a62a1203bc03900e2001c374802106520ecc00d81190d2501c60108007020e095c3b4404f85820eb457f8bc904f200960128b088097015c030402180f2008401c8007009e012c038807700fe0e7c046869a80ef01fc02c8367041608b456386bd06ba167435c8c4704e611c41598b65174501c653c85210a9e02ea027c04b0ed201fc35b404b809e1db41cf822d0095013e3c1839d0d9a302404284f5018a0342025c26d0d75008603c803900960e7c0278021075a015c116826d025630ac082859d0aaa12e435e835d01d21d0a01ec05703c50086027803900960e7c0a38395075a015c160800d01ea0e3c010803d03c608b41364021875a0e5411a8020807b0eb41ca803c809f012c02b80130f660d743d7402184160d9c06c802102c20d0c027403d974a087c01e80a1171d012e03c80070096015c02e8c9880c303ec1ae83610ddd01763b7835d0ed5013e02d8b7f1589012e6328785075a015c1ce878106ba0ee4208855708a6139c51b8aff04f20094025873b046604440a98bef16261ba404780c708e2082c0db82e680970b041d6839518f901060e887368043022411a8395156603640b0809500b6008405b403980661e5201bc35d06120eda019c033009e1e5a019c00700661c0c02080390e0600dc020c22d158e1b9201cc059010d00ce0038019006600de0438057014900ce019801902561f3412b835f0f9e004e0098410806700cc1af8776806732643ba40138cd62e92003c007006e1e5a003c0370f3e00dc0038013006e1adc019807904161ecc1ce8353024614044a1848104de1ea2019c10106ce01c400687af014e0c243d885b30706120422980e1007100b6238806080271d0459a820b01b22ff41bb8a4300c22e6c0198082800f00dc00386f70032))) (q (q (ReplayFast.packedGroup 5 0x147411f801100810156499803d1275011e4c5898d0042248a019c0470066010c01e8948808f287c4a38013144500ce4a28021144100be02189e4804f269c02189a0803f015449b4001803e046c2618000803f009c064811b01e2007c0238952803b007401989e5005e27c2019c03d006a277a00ec9ed13c200cc4fd400f803a003c04d40418012010202ac9fb00262782029c9d7139e00f44e9404d884e0b1a009c29d0025011e182801280870a5c009403d852a004a01cc293002500de1468012806b0a2c0094033850a004a017c281002500861518012803f01d4009401b9806045404c4019856a03dc009c019007a006c1a8801900421fcc1d0801f0f02004c01287f10d9600f4019871b005e1fbc0498bf100a602744b3403380320dac01e401f8032007a00dc01b0791007e010801f0fe5008600c808b0079007e0098025003200f45c5871b009a1fc200dc019098600f200cc019004a004e5c9801280331ae40098a79187200d2009c01f0032004c004801a8027007c00c8012800300040198039019e010a000c001006e008201ac0730f71008e011803504560082011c229045e008a016c3910582076200dc02d003600f40188046806f032c01b401180320042020c0350082008a012c69b004a130c561836f0e861d141828a0280a30e445c8404f909a04744324041899e0102009c013003501361d180ef00d10006000876480530004014404b80021c02023c0011005010e0008732808300043fd403d80021fd201dc0010f4d00e60008714806f00043f5403580021f82019c0010dc100b6000872a805700043e3402580021d2a011c0010eb900860008752803f000436a401b80021f9a009c0010ec2133c40140098036002403c83670026001a00dca8d14f2147451b80010f4e2e243e34013874e0192004ca8d00020024009801f0d860066000810e8027006c00980210416001c016822d0032317425c4021800200243d340138002006c0048013021e000435780f30d91006e63780010012004c11a80d9039e11c40878001146a1b42009c0010d8e1df401187e0801300240098393008d004e0098007011a006600087ac802731bc004cb93001200043b9400997260004004801301821f5a009c00900462a34008c0010d8100265c980078f6e00060008013003200241ce8011000e08c400d810b029e089c03c80210152015c3af401b8aae157c27385230a1a0db40268758803300041ce8019029e004c08580090022001c11380790036114c0ed85a70a460db4010c02b0fe1006e1d88149160209ec57f83950582049c07a8279071e016c18880248033000400880070abe) (ReplayFast.packedGroup 4 0x74031800d00be018200ec03100463154006803b000229a2006c001004600c4014801d001a00d401c8041007e018c5778053023e2624509803d140500fe019812100aa24da01cc04b00210036011803f001a00e201fc023003a03741f0802300b20074026804108cd00e6011801d09c2030c06e83d9006201640268ae300da1644025805108cd00d601a8023009626a401e89aa806b00044cc401d8002008c00e4027804e24aa004c039134a00844d14001809600240258031004600d401f804900ba000201ac04b004601741304027925e00d44964001805206bc00080468027019c01380130042267a017c01f004200ba01cc0370072269a037c93b006a24d2035c333129d011600382c100760cdc00bc025005a011413283db07b2005c18b406984060452033c92d125200f4497405187c2114422282388087012c021400780a2001a007c00f000d00b6016800680cb01ac00340618b2e001a02ec36f000d016e536800680b30d8c00340578752001a025c4c3000d010e1e4800680830f04003403b8722001a018c36b000d00ae015803112a200f44aa40318026010c515402b944e252c0108a24804b2f1c003402386d2001a008ca1d000d00265cb8007802200ec003802b001200c40254009802200ac01d8011001200940118c4f09ce)) (q (ReplayFast.packedGroup 3 0x98400d8024800b005c002800b001e00440224017903e04744334009800201640188068800b0014004811d00d5000e01182dd0005005600f802f00a9004e00080590062044a004c009004d00464728ae3009d003e005881f103a005a006c0310052001e01d8003800212ac0084001801a000401180590062007400c85810006004c01f800680072b8c27080c3035a000c016400780460164000801d00321604006803b035a000c003805700b60b040078015029a01ea003c14700460164000801d003216040d68003002600c4019800d00b6001c0168565089200d401581ed03ba088c38b403580b212740e5846c803b) (q (ReplayFast.packedGroup 1 0x844f8400580460164003800a800700340118001095606ac001805d1505000e0118047000212ac251802300b200c40018079000a004c004820300ca) (ReplayFast.packedGroup 0 0x430046000c00081ab0029000e00080230356000c002806f006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16828 : (runProg 6 (evenMask 217) (s16828,get4 s16828 0) p16828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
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
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h16 h22 h31 h46 h56 h62 h63 h64 h80 h84 h88 h103 h104 h106 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u84 Z1234 84) 88) 120)
  have u86 := (R u120 (R u88 (R u84 Z1240 84) 88) 120)
  have u96 := (R u120 (R u88 (R u84 Z1245 84) 88) 120)
  have u72 := (R u120 (R u88 (R u84 Z1246 84) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s16828 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5755,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u124 Z1443 124),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 Z2531 49),(R Z4211 u96 96)⟩,⟨⟨Z182,(R (R Z6314 u16 16) u80 80),Z182,Z182⟩,Z1819,Z2999,(R Z4652 u106 106)⟩,⟨⟨Z545,(R Z6604 u104 104),Z545,Z545⟩,(R u103 Z2029 103),Z3496,(R (R Z4961 u22 22) u86 86)⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R (R (R Z7076 u16 16) u80 80) u116 116),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,(R u109 Z2318 109),Z3830,(R Z5258 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6004,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1495 93),(R Z7691 u116 116),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2590 49),(R (R Z4346 u22 22) u86 86)⟩,⟨⟨Z300,(R (R Z6342 u16 16) u80 80),Z300,Z300⟩,Z1836,(R u124 Z3085 124),(R (R Z4761 u72 72) u106 106)⟩,⟨⟨Z573,(R (R Z6733 u16 16) u80 80),Z573,Z573⟩,Z2156,Z3618,(R Z5006 u96 96)⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R Z7356 u116 116),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,(R u63 (R u45 Z2394 45) 63),Z3881,(R (R Z5433 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6164,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R u49 Z2693 49),Z4451⟩,⟨⟨(R u65 Z441 65),Z6432,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u109 (R u103 Z1899 103) 109),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R (R Z4808 u22 22) u72 72) u86 86)⟩,⟨⟨(R Z617 u80 80),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,Z2225,Z3710,(R (R (R Z5091 u22 22) u86 86) u96 96)⟩,⟨⟨Z1323,(R (R Z7414 u16 16) u80 80),Z1323,Z1323⟩,Z2473,Z4051,(R (R Z5475 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6256,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1760 u106 106),(R u120 (R u88 Z2870 88) 120),(R (R Z4528 u96 96) u106 106)⟩,⟨⟨(R Z507 u106 106),Z6542,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1969,Z3427,Z4916⟩,⟨⟨Z722,(R (R Z6935 u16 16) u80 80),Z722,Z722⟩,Z2260,Z3765,Z5152⟩,⟨⟨Z1380,(R (R (R Z7445 u16 16) u80 80) u104 104),Z1380,Z1380⟩,(R u113 Z2511 113),Z4104,(R Z5603 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5960,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z7470 u16 16) u80 80),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u113 Z2555 113),(R Z4226 u106 106)⟩,⟨⟨(R u65 Z226 65),(R (R Z6321 u16 16) u80 80),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1823,(R u63 Z3018 63),Z4676⟩,⟨⟨Z551,(R Z6630 u116 116),Z551,Z551⟩,Z2048,Z3505,(R Z4973 u87 87)⟩,⟨⟨(R u84 Z924 84),(R (R Z7192 u16 16) u80 80),(R u84 Z924 84),(R u84 Z924 84)⟩,(R u109 Z2323 109),Z3854,Z5268⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6020,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1501 29),(R (R Z7802 u64 64) u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2614 113),(R (R Z4352 u22 22) u86 86)⟩,⟨⟨(R u103 Z341 103),Z6366,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1844,(R u124 Z3094 124),(R Z4774 u72 72)⟩,⟨⟨Z580,Z6769,Z580,Z580⟩,Z2189,Z3639,Z5015⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R Z7376 u64 64) u104 104),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,(R u109 (R u103 Z2410 103) 109),(R Z3980 u72 72),(R (R (R Z5443 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6192,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u49 (R u1 Z1679 1) 49),Z2734,Z4475⟩,⟨⟨Z471,Z6496,Z471,Z471⟩,Z1924,Z3328,(R Z4844 u72 72)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6833 u116 116),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z2237,Z3719,(R (R Z5096 u22 22) u86 86)⟩,⟨⟨Z1353,(R (R Z7420 u16 16) u80 80),Z1353,Z1353⟩,(R (R Z2486 u80 80) u104 104),(R (R Z4063 u22 22) u86 86),(R (R Z5494 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6268,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1765,(R u49 Z2895 49),(R Z4534 u96 96)⟩,⟨⟨(R Z511 u106 106),Z6564,(R Z511 u106 106),(R Z511 u106 106)⟩,(R Z1974 u104 104),Z3454,(R Z4926 u96 96)⟩,⟨⟨(R Z772 u80 80),(R (R Z6939 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u124 Z2285 124),Z3793,(R (R (R Z5211 u22 22) u86 86) u96 96)⟩,⟨⟨Z1408,(R (R Z7451 u16 16) u80 80),Z1408,Z1408⟩,(R u113 Z2518 113),(R Z4147 u96 96),(R Z5618 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5972 u16 16) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1484 93),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2574 u116 116),(R (R (R Z4314 u22 22) u86 86) u87 87)⟩,⟨⟨Z249,(R (R (R Z6326 u16 16) u80 80) u116 116),Z249,Z249⟩,Z1827,(R u124 Z3033 124),(R Z4738 u72 72)⟩,⟨⟨Z560,Z6648,Z560,Z560⟩,(R u109 Z2121 109),Z3582,(R Z4984 u106 106)⟩,⟨⟨(R Z959 u20 20),(R (R Z7200 u16 16) u80 80),(R Z959 u20 20),(R Z959 u20 20)⟩,(R u109 Z2357 109),Z3868,(R Z5292 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6052,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u62 (R u29 Z1507 29) 62),(R Z2626 u116 116),(R Z4427 u96 96)⟩,⟨⟨Z357,Z6392,Z357,Z357⟩,Z1859,(R u124 (R Z3103 u116 116) 124),(R (R (R (R Z4799 u22 22) u72 72) u86 86) u87 87)⟩,⟨⟨Z595,(R (R Z6779 u16 16) u80 80),Z595,Z595⟩,Z2199,Z3649,(R Z5036 u106 106)⟩,⟨⟨Z1167,(R (R Z7401 u16 16) u80 80),Z1167,Z1167⟩,(R u109 (R u103 Z2423 103) 109),(R (R Z4008 u72 72) u96 96),(R (R (R Z5455 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6216,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u113 (R u65 Z1705 65) 113),(R (R Z2785 u86 86) u126 126),Z4494⟩,⟨⟨Z486,(R Z6512 u116 116),Z486,Z486⟩,Z1936,Z3339,(R (R Z4854 u72 72) u96 96)⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z6861 u104 104),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,Z2242,Z3741,Z5118⟩,⟨⟨Z1357,(R (R Z7435 u16 16) u80 80),Z1357,Z1357⟩,(R u49 Z2496 49),(R Z4079 u96 96),(R (R Z5544 u87 87) u106 106)⟩⟩,⟨⟨⟨Z141,Z6288,Z141,Z141⟩,(R Z1791 u39 39),Z2946,(R Z4563 u106 106)⟩,⟨⟨Z522,Z6576,Z522,Z522⟩,(R u103 Z2020 103),Z3462,Z4931⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u45 Z2302 45),Z3799,(R (R Z5216 u22 22) u86 86)⟩,⟨⟨Z1413,(R (R (R Z7455 u16 16) u80 80) u116 116),Z1413,Z1413⟩,(R u49 Z2523 49),Z4155,(R (R Z5710 u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5992,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1489 93),(R (R Z7484 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2578 49),(R (R (R Z4326 u22 22) u86 86) u96 96)⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z6334 u16 16) u80 80),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,Z1832,(R Z3051 u127 127),(R (R Z4744 u72 72) u106 106)⟩,⟨⟨Z564,Z6692,Z564,Z564⟩,Z2146,Z3613,(R Z4995 u106 106)⟩,⟨⟨(R Z988 u87 87),(R (R Z7297 u16 16) u80 80),(R Z988 u87 87),(R Z988 u87 87)⟩,Z2382,Z3876,(R (R (R (R Z5424 u22 22) u86 86) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6112 u16 16) u80 80),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R Z2652 u20 20) u60 60),(R Z4442 u106 106)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z6416,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R (R Z1869 u104 104) u116 116),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R (R Z4803 u22 22) u72 72) u86 86)⟩,⟨⟨(R Z613 u80 80),(R (R Z6786 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,Z2219,Z3672,Z5060⟩,⟨⟨(R u93 Z1292 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z4022 u72 72) u106 106),(R (R Z5464 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6236 u16 16) u80 80),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1750,(R (R Z2810 u39 39) u56 56),(R Z4518 u96 96)⟩,⟨⟨Z497,Z6528,Z497,Z497⟩,(R Z1945 u46 46),Z3359,(R (R Z4906 u22 22) u86 86)⟩,⟨⟨(R Z718 u80 80),(R (R Z6902 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,Z2247,Z3761,(R (R Z5141 u96 96) u106 106)⟩,⟨⟨Z1368,(R (R Z7441 u16 16) u80 80),Z1368,Z1368⟩,(R u113 Z2506 113),Z4084,(R Z5572 u87 87)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z6308 u16 16) u80 80),(R Z165 u20 20),(R Z165 u20 20)⟩,(R u103 Z1808 103),(R Z2970 u60 60),(R Z4595 u106 106)⟩,⟨⟨Z541,Z6588,Z541,Z541⟩,(R (R u103 Z2025 103) u104 104),Z3488,(R (R Z4956 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7072 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2314 109),Z3813,(R Z5236 u96 96)⟩,⟨⟨Z1425,(R (R (R Z7461 u16 16) u80 80) u104 104),Z1425,Z1425⟩,(R u49 Z2527 49),(R (R Z4195 u22 22) u86 86),(R (R Z5732 u96 96) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5769 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u49 Z2532 49),(R Z4212 u96 96)⟩,⟨⟨(R u84 Z187 84),(R (R Z6316 u16 16) u80 80),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1820,(R u63 Z3011 63),(R Z4654 u106 106)⟩,⟨⟨Z547,(R (R Z6608 u104 104) u116 116),Z547,Z547⟩,Z2041,Z3498,(R (R Z4968 u87 87) u96 96)⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z7079 u16 16) u80 80),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,(R u109 Z2319 109),Z3845,(R Z5259 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6008 u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1498 93),(R (R Z7706 u104 104) u116 116),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2591 49),(R (R Z4347 u22 22) u86 86)⟩,⟨⟨Z302,(R (R Z6344 u16 16) u80 80),Z302,Z302⟩,Z1837,(R u124 Z3088 124),(R (R (R Z4769 u22 22) u72 72) u86 86)⟩,⟨⟨Z574,(R (R Z6749 u16 16) u80 80),Z574,Z574⟩,(R Z2157 u46 46),Z3619,(R Z5007 u96 96)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R Z7362 u104 104),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,(R u45 Z2395 45),Z3882,(R (R Z5434 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6176 u16 16) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2708 113),Z4452⟩,⟨⟨(R u65 Z447 65),Z6436,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u109 Z1905 109),(R u124 (R u120 Z3307 120) 124),(R (R Z4821 u72 72) u87 87)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6809,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z2229,Z3715,(R (R Z5092 u22 22) u86 86)⟩,⟨⟨Z1327,(R (R (R Z7415 u16 16) u80 80) u104 104),Z1327,Z1327⟩,(R (R Z2483 u80 80) u104 104),Z4054,(R (R Z5476 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6260,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1761,(R u120 (R u88 Z2875 88) 120),(R Z4530 u96 96)⟩,⟨⟨(R Z508 u106 106),Z6544,(R Z508 u106 106),(R Z508 u106 106)⟩,(R Z1971 u104 104),Z3430,(R (R Z4922 u22 22) u86 86)⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z6936 u16 16) u80 80),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,(R u124 Z2274 124),Z3767,(R Z5158 u106 106)⟩,⟨⟨Z1404,(R (R Z7446 u16 16) u80 80),Z1404,Z1404⟩,(R u113 Z2512 113),Z4123,Z5608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5964,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u124 Z1455 124),(R (R Z7472 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u113 Z2556 113),(R Z4227 u106 106)⟩,⟨⟨(R u65 Z232 65),(R (R Z6322 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1824,(R Z3023 u60 60),(R Z4733 u72 72)⟩,⟨⟨Z555,(R Z6632 u116 116),Z555,Z555⟩,(R (R Z2053 u39 39) u56 56),Z3506,Z4979⟩,⟨⟨(R Z934 u86 86),(R (R (R Z7194 u16 16) u80 80) u104 104),(R Z934 u86 86),(R Z934 u86 86)⟩,(R u109 Z2325 109),Z3857,(R Z5270 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6024,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1503 29),(R (R Z7806 u104 104) u116 116),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2615 113),(R Z4370 u87 87)⟩,⟨⟨(R u103 Z344 103),Z6368,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1846,(R u124 Z3097 124),(R Z4775 u72 72)⟩,⟨⟨Z581,Z6770,Z581,Z581⟩,Z2192,Z3641,Z5016⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R Z7387 u64 64) u116 116),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,(R u109 Z2412 109),(R Z3998 u72 72),(R (R (R Z5447 u22 22) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6200,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u113 (R u65 Z1695 65) 113),(R (R Z2757 u22 22) u56 56),(R Z4486 u106 106)⟩,⟨⟨Z472,Z6500,Z472,Z472⟩,Z1925,Z3331,(R (R Z4849 u72 72) u96 96)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6846,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z2238,Z3733,(R (R Z5097 u22 22) u86 86)⟩,⟨⟨Z1354,(R (R Z7421 u16 16) u80 80),Z1354,Z1354⟩,(R (R Z2487 u80 80) u104 104),Z4070,(R Z5516 u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6272 u116 116),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1786 u39 39),(R u113 Z2927 113),(R Z4536 u96 96)⟩,⟨⟨Z512,(R Z6572 u104 104),Z512,Z512⟩,(R Z1976 u104 104),Z3456,Z4927⟩,⟨⟨(R Z773 u80 80),(R (R (R Z6940 u16 16) u80 80) u116 116),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u124 Z2287 124),Z3794,(R (R Z5212 u22 22) u86 86)⟩,⟨⟨Z1409,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1409,Z1409⟩,(R u113 Z2519 113),(R Z4148 u96 96),(R Z5633 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5976,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1485 93),(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2575,(R (R Z4318 u22 22) u86 86)⟩,⟨⟨Z262,(R (R (R Z6328 u16 16) u80 80) u116 116),Z262,Z262⟩,Z1828,(R u124 Z3034 124),(R (R Z4740 u72 72) u96 96)⟩,⟨⟨Z561,(R Z6664 u116 116),Z561,Z561⟩,(R u109 Z2122 109),Z3585,Z4985⟩,⟨⟨(R Z960 u20 20),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z960 u20 20),(R Z960 u20 20)⟩,(R u109 Z2359 109),Z3873,Z5298⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6068,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u62 (R u29 Z1510 29) 62),(R (R Z2649 u56 56) u60 60),(R Z4428 u96 96)⟩,⟨⟨Z360,Z6396,Z360,Z360⟩,(R (R Z1865 u104 104) u116 116),(R u124 (R Z3104 u116 116) 124),(R (R (R Z4800 u22 22) u72 72) u86 86)⟩,⟨⟨Z600,(R (R Z6783 u16 16) u80 80),Z600,Z600⟩,Z2209,Z3651,(R Z5037 u106 106)⟩,⟨⟨(R u93 Z1281 93),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2435,(R Z4010 u72 72),(R (R (R (R Z5457 u22 22) u86 86) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6224,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1723,Z2787,(R Z4514 u96 96)⟩,⟨⟨Z488,Z6516,Z488,Z488⟩,Z1937,Z3351,(R (R Z4861 u72 72) u106 106)⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z6862 u64 64) u104 104),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,Z2243,Z3756,Z5122⟩,⟨⟨Z1358,(R (R (R Z7436 u16 16) u80 80) u104 104),Z1358,Z1358⟩,(R u49 Z2497 49),(R Z4080 u96 96),(R Z5553 u87 87)⟩⟩,⟨⟨⟨Z148,(R (R Z6296 u16 16) u80 80),Z148,Z148⟩,(R u103 Z1796 103),(R u62 Z2953 62),(R Z4564 u106 106)⟩,⟨⟨Z531,(R Z6578 u116 116),Z531,Z531⟩,(R u103 Z2021 103),Z3463,(R (R Z4953 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7068 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u45 Z2306 45),Z3800,(R (R Z5217 u22 22) u86 86)⟩,⟨⟨Z1414,(R (R Z7458 u16 16) u80 80),Z1414,Z1414⟩,(R u49 Z2524 49),(R Z4163 u106 106),(R Z5711 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5996,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1490 93),(R (R Z7486 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2579 49),(R (R (R Z4327 u22 22) u86 86) u96 96)⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z6336 u16 16) u80 80),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,Z1833,(R u124 Z3079 124),(R (R (R Z4753 u22 22) u72 72) u86 86)⟩,⟨⟨Z565,Z6696,Z565,Z565⟩,Z2150,Z3614,(R Z5002 u96 96)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z7305 u16 16) u80 80),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,(R u45 Z2383 45),Z3878,(R (R (R Z5425 u22 22) u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6120,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z4443 u106 106)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z6420 u104 104),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R (R Z1870 u104 104) u116 116),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R (R Z4804 u22 22) u72 72) u86 86)⟩,⟨⟨(R Z614 u80 80),(R (R (R Z6787 u16 16) u80 80) u116 116),(R Z614 u80 80),(R Z614 u80 80)⟩,Z2220,Z3691,(R Z5062 u96 96)⟩,⟨⟨Z1307,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1307,Z1307⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z4023 u72 72) u106 106),(R (R (R Z5466 u22 22) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6240,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1751,(R u120 (R u103 Z2816 103) 120),(R Z4520 u96 96)⟩,⟨⟨Z499,Z6534,Z499,Z499⟩,Z1956,Z3395,(R Z4907 u87 87)⟩,⟨⟨(R Z719 u80 80),(R (R Z6917 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,Z2249,Z3762,(R Z5142 u96 96)⟩,⟨⟨Z1369,(R (R Z7442 u16 16) u80 80),Z1369,Z1369⟩,(R u113 Z2508 113),Z4087,Z5588⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z6310 u16 16) u80 80),(R Z166 u20 20),(R Z166 u20 20)⟩,(R u103 Z1809 103),(R u124 Z2976 124),(R Z4596 u106 106)⟩,⟨⟨Z542,Z6592,Z542,Z542⟩,(R (R u103 Z2026 103) u104 104),Z3489,(R (R Z4957 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7073 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z2315 109),Z3820,Z5241⟩,⟨⟨(R (R Z1437 u20 20) u60 60),(R (R (R (R Z7462 u16 16) u80 80) u104 104) u116 116),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u49 Z2528 49),Z4202,(R (R Z5733 u96 96) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5838 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u124 Z1449 124),(R (R (R Z7468 u16 16) u80 80) u116 116),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2553 113),Z4215⟩,⟨⟨(R Z189 u72 72),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1821,(R u63 Z3012 63),(R Z4655 u106 106)⟩,⟨⟨Z548,(R Z6616 u104 104),Z548,Z548⟩,Z2043,Z3500,(R Z4969 u87 87)⟩,⟨⟨(R Z907 u20 20),(R (R Z7080 u16 16) u80 80),(R Z907 u20 20),(R Z907 u20 20)⟩,(R u109 Z2320 109),Z3848,(R (R Z5261 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6012,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1499 93),(R Z7746 u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2612 113),(R (R Z4350 u22 22) u86 86)⟩,⟨⟨Z306,(R (R (R Z6348 u16 16) u64 64) u80 80),Z306,Z306⟩,Z1838,(R u124 Z3090 124),(R Z4771 u72 72)⟩,⟨⟨Z575,(R (R Z6764 u16 16) u80 80),Z575,Z575⟩,(R Z2158 u46 46),Z3620,Z5012⟩,⟨⟨(R u84 Z1023 84),(R Z7364 u116 116),(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R u63 (R u45 Z2398 45) 63),Z3885,(R (R (R Z5436 u22 22) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6180,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2713 113),(R Z4470 u96 96)⟩,⟨⟨Z455,Z6440,Z455,Z455⟩,(R u109 (R u103 Z1911 103) 109),Z3318,(R (R Z4831 u72 72) u106 106)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6829,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z2235,Z3716,(R (R Z5093 u22 22) u86 86)⟩,⟨⟨Z1330,(R (R Z7416 u16 16) u80 80),Z1330,Z1330⟩,(R Z2484 u80 80),Z4055,(R (R (R Z5488 u22 22) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6262 u104 104),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1762 u106 106),(R u120 (R u88 Z2881 88) 120),(R Z4531 u96 96)⟩,⟨⟨(R Z509 u106 106),(R Z6546 u116 116),(R Z509 u106 106),(R Z509 u106 106)⟩,(R Z1972 u104 104),Z3451,(R Z4923 u87 87)⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R Z6937 u16 16) u80 80),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,(R u124 Z2276 124),Z3769,(R Z5173 u106 106)⟩,⟨⟨Z1406,(R (R (R Z7447 u16 16) u80 80) u116 116),Z1406,Z1406⟩,(R u113 Z2514 113),(R (R Z4130 u22 22) u86 86),Z5611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5968,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u113 Z2557 113),Z4230⟩,⟨⟨Z244,(R (R Z6324 u16 16) u80 80),Z244,Z244⟩,Z1825,(R u124 Z3028 124),(R Z4734 u72 72)⟩,⟨⟨Z556,Z6636,Z556,Z556⟩,Z2083,Z3566,Z4981⟩,⟨⟨Z954,(R (R (R Z7196 u16 16) u80 80) u116 116),Z954,Z954⟩,(R u109 Z2326 109),Z3861,(R Z5278 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6042 u16 16) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u62 (R u29 Z1504 29) 62),(R u113 Z2616 113),(R (R Z4378 u87 87) u96 96)⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z6376,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,Z1848,(R u124 (R Z3100 u116 116) 124),(R (R Z4777 u72 72) u106 106)⟩,⟨⟨Z585,(R Z6771 u104 104),Z585,Z585⟩,Z2197,Z3642,(R Z5022 u106 106)⟩,⟨⟨(R (R u84 Z1039 84) u116 116),(R (R Z7398 u16 16) u80 80),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,(R u109 (R u103 Z2419 103) 109),(R (R Z4006 u72 72) u96 96),(R (R Z5449 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6202 u104 104),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u113 (R u65 Z1701 65) 113),(R u120 Z2763 120),(R Z4487 u106 106)⟩,⟨⟨Z475,(R Z6504 u104 104),Z475,Z475⟩,Z1927,Z3333,(R (R Z4850 u72 72) u96 96)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6847 u64 64),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z2239,Z3735,(R (R Z5108 u87 87) u106 106)⟩,⟨⟨Z1355,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1355,Z1355⟩,(R u49 Z2490 49),Z4075,(R (R (R Z5535 u87 87) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6280,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1788 u39 39),(R u113 Z2933 113),Z4556⟩,⟨⟨Z518,Z6573,Z518,Z518⟩,(R u103 Z2015 103),Z3458,Z4928⟩,⟨⟨(R Z774 u80 80),(R (R Z6943 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u124 Z2288 124),Z3795,(R (R Z5213 u22 22) u86 86)⟩,⟨⟨Z1410,(R (R (R Z7453 u16 16) u80 80) u104 104),Z1410,Z1410⟩,(R u113 Z2521 113),Z4151,Z5638⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5980,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1486 93),(R (R Z7481 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2576 49),(R (R Z4322 u22 22) u86 86)⟩,⟨⟨Z282,(R (R Z6330 u16 16) u80 80),Z282,Z282⟩,Z1830,(R u124 Z3035 124),(R Z4741 u72 72)⟩,⟨⟨Z562,(R Z6668 u116 116),Z562,Z562⟩,(R u109 Z2128 109),Z3589,Z4986⟩,⟨⟨(R u84 Z970 84),(R Z7256 u64 64),(R u84 Z970 84),(R u84 Z970 84)⟩,(R u109 Z2364 109),Z3874,(R (R (R Z5418 u22 22) u86 86) u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6092,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u93 Z1532 93),(R (R (R Z2650 u20 20) u56 56) u60 60),Z4430⟩,⟨⟨Z366,Z6408,Z366,Z366⟩,(R (R Z1867 u104 104) u116 116),(R u109 (R u93 Z3150 93) 109),(R (R (R Z4801 u22 22) u72 72) u86 86)⟩,⟨⟨Z606,(R (R Z6784 u16 16) u80 80),Z606,Z606⟩,Z2211,Z3656,Z5042⟩,⟨⟨(R u93 Z1286 93),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2440,(R Z4012 u72 72),(R (R (R Z5458 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6228,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1735,(R u63 Z2802 63),(R Z4515 u96 96)⟩,⟨⟨Z491,Z6520,Z491,Z491⟩,Z1940,Z3352,(R Z4863 u72 72)⟩,⟨⟨Z714,(R Z6872 u116 116),Z714,Z714⟩,Z2244,Z3758,(R Z5127 u96 96)⟩,⟨⟨Z1359,(R (R Z7437 u16 16) u80 80),Z1359,Z1359⟩,(R u49 Z2502 49),Z4082,(R (R Z5566 u87 87) u106 106)⟩⟩,⟨⟨⟨Z159,(R (R Z6298 u16 16) u80 80),Z159,Z159⟩,(R u103 Z1797 103),(R u62 Z2964 62),Z4568⟩,⟨⟨Z536,(R Z6580 u116 116),Z536,Z536⟩,(R u103 Z2022 103),Z3465,(R (R Z4954 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7069 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R (R (R u45 Z2312 45) u46 46) u61 61),Z3810,(R (R Z5224 u87 87) u96 96)⟩,⟨⟨Z1416,(R (R Z7459 u16 16) u80 80),Z1416,Z1416⟩,(R u49 Z2525 49),Z4167,(R Z5712 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5998 u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1492 93),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2586 49),(R (R (R Z4342 u22 22) u86 86) u106 106)⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R (R Z6338 u16 16) u80 80),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,Z1834,(R u124 Z3081 124),(R Z4755 u72 72)⟩,⟨⟨Z567,Z6704,Z567,Z567⟩,Z2151,Z3615,(R Z5003 u96 96)⟩,⟨⟨(R u84 Z1017 84),Z7323,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u63 (R u45 Z2385 45) 63),Z3879,(R (R (R Z5426 u22 22) u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6136,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z2654 u20 20) u56 56) u60 60),Z4447⟩,⟨⟨(R u1 Z408 1),Z6424,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1871,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R (R (R Z4806 u22 22) u72 72) u86 86) u106 106)⟩,⟨⟨Z615,(R (R Z6790 u16 16) u80 80),Z615,Z615⟩,Z2223,Z3707,(R Z5066 u106 106)⟩,⟨⟨Z1321,(R (R Z7412 u16 16) u80 80),Z1321,Z1321⟩,(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z4031 u72 72),(R (R Z5467 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6244,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1754,(R u120 (R u103 Z2819 103) 120),(R (R Z4526 u96 96) u106 106)⟩,⟨⟨Z502,Z6536,Z502,Z502⟩,Z1967,Z3399,Z4908⟩,⟨⟨(R Z720 u80 80),(R (R Z6932 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,Z2253,Z3763,(R Z5143 u96 96)⟩,⟨⟨Z1370,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1370,Z1370⟩,(R u113 Z2509 113),Z4088,Z5589⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z6312 u16 16) u80 80),(R Z167 u20 20),(R Z167 u20 20)⟩,Z1815,(R u124 Z2987 124),(R Z4650 u106 106)⟩,⟨⟨Z543,Z6596,Z543,Z543⟩,(R (R u103 Z2027 103) u104 104),Z3491,(R (R (R Z4959 u22 22) u86 86) u106 106)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z2316 109),Z3823,Z5242⟩,⟨⟨(R u84 Z1441 84),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u49 Z2529 49),Z4203,(R Z5738 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5956,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1453 84),(R (R Z7469 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u113 Z2554 113),Z4216⟩,⟨⟨(R u65 Z221 65),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1822,(R u63 Z3016 63),(R Z4656 u106 106)⟩,⟨⟨Z550,(R Z6620 u104 104),Z550,Z550⟩,Z2045,Z3503,(R (R Z4972 u87 87) u106 106)⟩,⟨⟨(R u84 Z923 84),(R (R Z7189 u16 16) u80 80),(R u84 Z923 84),(R u84 Z923 84)⟩,(R u109 Z2322 109),Z3852,(R Z5262 u96 96)⟩⟩,⟨⟨⟨Z35,Z6016,Z35,Z35⟩,⟨Z1500,(R Z7757 u116 116),Z1500,Z1500⟩,(R u113 Z2613 113),(R (R Z4351 u22 22) u86 86)⟩,⟨⟨Z308,Z6360,Z308,Z308⟩,Z1840,(R u124 Z3091 124),(R (R Z4773 u72 72) u96 96)⟩,⟨⟨Z579,Z6766,Z579,Z579⟩,(R Z2159 u46 46),Z3633,(R Z5014 u106 106)⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R Z7371 u104 104) u116 116),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,(R u109 Z2409 109),Z3886,(R (R Z5438 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6184,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u49 (R u1 Z1678 1) 49),Z2731,(R Z4471 u96 96)⟩,⟨⟨Z459,Z6444,Z459,Z459⟩,(R u109 (R u103 Z1912 103) 109),Z3326,(R Z4833 u72 72)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6831 u104 104),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z2236,Z3718,(R (R (R Z5095 u22 22) u86 86) u106 106)⟩,⟨⟨Z1352,(R (R (R Z7417 u16 16) u80 80) u116 116),Z1352,Z1352⟩,(R (R Z2485 u80 80) u104 104),(R (R Z4062 u22 22) u86 86),(R (R (R Z5489 u22 22) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6264 u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1763 u106 106),(R u120 (R (R Z2887 u104 104) u116 116) 120),(R Z4532 u96 96)⟩,⟨⟨(R Z510 u106 106),(R Z6548 u116 116),(R Z510 u106 106),(R Z510 u106 106)⟩,(R Z1973 u104 104),Z3452,Z4924⟩,⟨⟨(R Z771 u80 80),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u124 Z2278 124),Z3773,(R (R Z5209 u22 22) u86 86)⟩,⟨⟨Z1407,(R (R Z7450 u16 16) u80 80),Z1407,Z1407⟩,(R u113 Z2515 113),(R Z4146 u96 96),Z5612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5970 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R Z7476 u16 16) u80 80) u116 116),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,(R u113 Z2558 113),Z4234⟩,⟨⟨Z247,(R (R (R Z6325 u16 16) u80 80) u116 116),Z247,Z247⟩,Z1826,(R u124 Z3029 124),(R (R (R Z4736 u22 22) u72 72) u86 86)⟩,⟨⟨Z557,Z6644,Z557,Z557⟩,(R u45 Z2084 45),Z3581,Z4982⟩,⟨⟨(R Z957 u20 20),(R (R Z7199 u16 16) u80 80),(R Z957 u20 20),(R Z957 u20 20)⟩,(R u109 Z2328 109),Z3866,Z5279⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6044 u16 16) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u29 Z1506 29),(R u113 Z2617 113),(R Z4381 u87 87)⟩,⟨⟨Z354,Z6388,Z354,Z354⟩,Z1853,(R u124 (R Z3102 u116 116) 124),(R Z4779 u72 72)⟩,⟨⟨Z593,(R Z6773 u116 116),Z593,Z593⟩,Z2198,Z3644,Z5023⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R Z7400 u16 16) u80 80),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R u109 Z2421 109),(R (R Z4007 u72 72) u96 96),(R (R (R Z5454 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6208,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u113 (R u65 Z1704 65) 113),(R u120 Z2772 120),Z4491⟩,⟨⟨Z478,Z6508,Z478,Z478⟩,Z1934,Z3337,(R (R (R Z4852 u72 72) u96 96) u106 106)⟩,⟨⟨Z671,(R Z6848 u104 104),Z671,Z671⟩,Z2240,Z3739,Z5117⟩,⟨⟨Z1356,(R (R Z7434 u16 16) u80 80),Z1356,Z1356⟩,(R u49 Z2495 49),(R Z4078 u96 96),(R (R Z5536 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6284,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1789,Z2942,(R Z4562 u106 106)⟩,⟨⟨Z519,Z6574,Z519,Z519⟩,(R u103 Z2016 103),Z3460,(R Z4930 u106 106)⟩,⟨⟨Z830,(R (R Z6944 u16 16) u80 80),Z830,Z830⟩,(R Z2290 u106 106),Z3797,(R (R (R Z5215 u22 22) u86 86) u106 106)⟩,⟨⟨Z1411,(R (R Z7454 u16 16) u80 80),Z1411,Z1411⟩,Z2522,Z4152,(R Z5708 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5988,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1488 93),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2577 49),(R (R (R Z4325 u22 22) u86 86) u96 96)⟩,⟨⟨Z291,(R (R Z6332 u16 16) u80 80),Z291,Z291⟩,Z1831,Z3041,(R Z4742 u72 72)⟩,⟨⟨Z563,Z6680,Z563,Z563⟩,(R Z2133 u106 106),Z3591,(R Z4991 u96 96)⟩,⟨⟨(R u84 Z971 84),(R (R Z7271 u64 64) u104 104),(R u84 Z971 84),(R u84 Z971 84)⟩,(R (R Z2381 u106 106) u126 126),Z3875,(R (R (R (R Z5420 u22 22) u86 86) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6096,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 Z1591 93),(R (R Z2651 u20 20) u56 56),Z4431⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z6412,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R Z1868 u116 116),(R u109 (R u93 Z3151 93) 109),(R (R (R (R Z4802 u22 22) u72 72) u86 86) u96 96)⟩,⟨⟨(R Z612 u80 80),(R (R (R Z6785 u16 16) u80 80) u104 104),(R Z612 u80 80),(R Z612 u80 80)⟩,Z2217,Z3668,(R (R Z5058 u22 22) u86 86)⟩,⟨⟨(R u93 Z1287 93),(R (R Z7408 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R Z2457 u16 16) u46 46),(R Z4016 u72 72),(R (R (R Z5459 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6233 u16 16) u80 80),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1736,(R u63 Z2805 63),(R Z4516 u96 96)⟩,⟨⟨Z496,Z6524,Z496,Z496⟩,Z1943,Z3357,Z4904⟩,⟨⟨Z715,(R (R Z6886 u16 16) u80 80),Z715,Z715⟩,Z2246,Z3759,(R Z5138 u96 96)⟩,⟨⟨Z1360,(R (R (R Z7438 u16 16) u80 80) u116 116),Z1360,Z1360⟩,(R u49 Z2505 49),Z4083,(R (R Z5567 u87 87) u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z6300 u16 16) u80 80),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u103 Z1798 103),(R u62 Z2965 62),Z4572⟩,⟨⟨Z539,Z6584,Z539,Z539⟩,(R (R u103 Z2024 103) u104 104),Z3467,(R (R (R Z4955 u22 22) u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7071 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 Z2313 109),Z3811,(R (R Z5228 u87 87) u106 106)⟩,⟨⟨Z1419,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1419,Z1419⟩,(R u49 Z2526 49),(R (R Z4194 u22 22) u86 86),(R (R Z5718 u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6000 u104 104),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1493 93),(R Z7689 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2587 49),(R (R (R Z4343 u22 22) u86 86) u106 106)⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R (R Z6340 u16 16) u80 80),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,Z1835,(R u124 Z3084 124),(R (R Z4757 u72 72) u96 96)⟩,⟨⟨Z568,(R (R Z6716 u16 16) u80 80),Z568,Z568⟩,Z2152,Z3617,(R (R Z5005 u96 96) u106 106)⟩,⟨⟨(R u84 Z1018 84),(R Z7354 u104 104),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u45 Z2386 45),Z3880,(R (R (R Z5432 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6140 u104 104),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R u49 Z2682 49),Z4450⟩,⟨⟨(R u65 Z434 65),(R Z6428 u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1894 u39 39),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R (R Z4807 u22 22) u72 72) u86 86)⟩,⟨⟨(R Z616 u80 80),(R (R Z6791 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,Z2224,Z3708,Z5067⟩,⟨⟨Z1322,(R (R Z7413 u16 16) u80 80),Z1322,Z1322⟩,Z2467,(R Z4032 u72 72),(R (R (R Z5474 u22 22) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6252,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1759 u106 106),(R u120 Z2868 120),(R (R Z4527 u96 96) u106 106)⟩,⟨⟨Z506,(R Z6540 u104 104),Z506,Z506⟩,Z1968,Z3422,(R Z4914 u106 106)⟩,⟨⟨(R Z721 u80 80),(R (R Z6933 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,Z2255,Z3764,(R Z5150 u106 106)⟩,⟨⟨Z1375,(R (R Z7444 u16 16) u80 80),Z1375,Z1375⟩,(R u113 Z2510 113),(R Z4094 u106 106),(R Z5598 u96 96)⟩⟩,⟨⟨⟨Z176,(R (R Z6313 u16 16) u80 80),Z176,Z176⟩,Z1818,(R (R Z2997 u106 106) u126 126),(R Z4651 u106 106)⟩,⟨⟨Z544,(R Z6600 u64 64),Z544,Z544⟩,(R (R u103 Z2028 103) u104 104),Z3495,(R (R Z4960 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7075 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z2317 109),Z3824,(R Z5247 u96 96)⟩,⟨⟨Z1442,(R (R (R Z7464 u16 16) u80 80) u104 104),Z1442,Z1442⟩,(R u49 Z2530 49),(R Z4210 u96 96),(R Z5754 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16828 ok16828)
