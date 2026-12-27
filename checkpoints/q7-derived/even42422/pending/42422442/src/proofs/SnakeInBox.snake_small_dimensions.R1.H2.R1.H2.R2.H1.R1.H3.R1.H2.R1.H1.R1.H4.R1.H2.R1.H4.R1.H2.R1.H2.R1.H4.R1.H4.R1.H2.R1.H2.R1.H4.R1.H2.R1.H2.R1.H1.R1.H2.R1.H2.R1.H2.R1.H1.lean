import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s32465 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7516741648) (lf 57349) (lf 57349)) (node (lf 11611234443) (lf 1144031961552699408) (lf 11611234443) (lf 11611234443)) (node (lf 64327135043605) (lf 954863183003811894) (lf 64327135043605) (lf 64327135043605)) (node (lf 113039213253971786519593046) (lf 1153035862943596552) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 7305658333200028598407) (lf 94568939520044) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517816152213) (lf 116555749425182) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338079) (lf 1130484879457419272) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902529118) (lf 8707601874500905631764) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7748434236364146507923) (lf 954873085252239432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341879) (lf 9371909852132142661672) (lf 8523341879) (lf 8523341879)) (node (lf 15638257863) (lf 11006861348) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 8707755005684329529380) (lf 3195173) (lf 3195173))) (node (node (lf 88255274378863047984037892) (lf 139646432690192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 7822239238048180518958) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943791) (lf 1107993268728021060) (lf 16040943791) (lf 16040943791)) (node (lf 3514795) (lf 7674737355146901635140) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 100066497314846) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 92365419511838) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804116164807) (lf 9372080996614564446262) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310192311) (lf 91268860657676) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 900812293645844612) (lf 954858789453594670) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93696104730989123407855654) (lf 1135043453861691422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892581) (lf 140747891343368) (lf 1892581) (lf 1892581)) (node (lf 17249067261) (lf 8707601875600417259542) (lf 17249067261) (lf 17249067261))) (node (node (lf 1237015) (lf 1144030864524427348) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 9297942734051098345516) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487591464) (lf 891803996086911014) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408175) (lf 936839987327336486) (lf 3408175) (lf 3408175))) (node (node (lf 30239724199943) (lf 963864884028997648) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663115) (lf 963865985285799982) (lf 1663115) (lf 1663115)) (node (lf 7986913395) (lf 140754334580840) (lf 7986913395) (lf 7986913395)) (node (lf 3457393) (lf 1153049061244076102) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9463472261) (lf 138546787147806) (lf 9463472261) (lf 9463472261)) (node (lf 131403384971431) (lf 810743593928343582) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120967253) (lf 963886876006727764) (lf 8120967253) (lf 8120967253)) (node (lf 8121131065) (lf 6051198666989325418510) (lf 8121131065) (lf 8121131065))) (node (node (lf 94567463469188) (lf 1144021519413788718) (lf 94567463469188) (lf 94567463469188)) (node (lf 66524279136297) (lf 9150368779262130241576) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315726437) (lf 1130493676355878932) (lf 7315726437) (lf 7315726437)) (node (lf 3482023) (lf 747687701855387684) (lf 3482023) (lf 3482023))) (node (node (lf 10134659209) (lf 138549404860512) (lf 10134659209) (lf 10134659209)) (node (lf 12027664485213765386246) (lf 7822320301741961707564) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040960235) (lf 15570526312) (lf 16040960235) (lf 16040960235)) (node (lf 3473723) (lf 16509747256) (lf 3473723) (lf 3473723))) (node (node (lf 8486322021408760414342) (lf 900818886352863248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16040681671) (lf 7896026217641687826484) (lf 16040681671) (lf 16040681671)) (node (lf 112434528969722038816768052) (lf 90169080578056) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3416479))) (node (node (node (lf 1543626759) (lf 1116985074618007587) (lf 1543626759) (lf 1543626759)) (node (lf 12282388627) (lf 1135006070465789982) (lf 12282388627) (lf 12282388627)) (node (lf 1810587) (lf 1135024762163822678) (lf 1810587) (lf 1810587)) (node (lf 2089211) (lf 130851414065166) (lf 2089211) (lf 2089211))) (node (node (lf 11745222791) (lf 963870386754863158) (lf 11745222791) (lf 11745222791)) (node (lf 1466539) (lf 9371765736944066543656) (lf 1466539) (lf 1466539)) (node (lf 16443547845) (lf 1130494776001740822) (lf 16443547845) (lf 16443547845)) (node (lf 3211543) (lf 17181212708) (lf 3211543) (lf 3211543))) (node (node (lf 10551960982613777367054) (lf 1144050653250650179) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5436416071) (lf 1116987273641721900) (lf 5436416071) (lf 5436416071)) (node (lf 1135037413930598572) (lf 114359611818040) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3391821) (lf 17181818990) (lf 3391821) (lf 3391821))) (node (node (lf 128104447402149) (lf 963880277192015888) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510223377) (lf 9298122882434240004148) (lf 6510223377) (lf 6510223377)) (node (lf 139104664330421) (lf 134149546344456) (lf 139104664330421) (lf 139104664330421)) (lf 107213926793232)))) (node (node (node (node (lf 286739) (lf 138549404860432) (lf 286739) (lf 286739)) (node (lf 8633859947400709554314) (lf 139646433230864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1098999269653364932) (lf 9371900852629469298742) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775538359) (lf 78074720927756) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 40134926016521) (lf 107213927350316) (lf 40134926016521) (lf 40134926016521)) (node (lf 134152566751396) (lf 117654187327518) (lf 134152566751396) (lf 134152566751396)) (node (lf 1827031) (lf 10402988040) (lf 1827031) (lf 1827031)) (node (lf 115457101795695841518534718) (lf 9932570644) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3556941829) (lf 1135017065582231619) (lf 3556941829) (lf 3556941829)) (node (lf 1564855) (lf 1144006672785342504) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 1130511269615927332) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 1153051257985663012) (lf 3162407) (lf 3162407))) (node (node (lf 125905692598437) (lf 954855485616750608) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035269) (lf 9150404811357684154414) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114718383) (lf 1044943975603830854) (lf 17114718383) (lf 17114718383)) (node (lf 3309923) (lf 9076689904751377694788) (lf 3309923) (lf 3309923)))) (node (node (node (lf 7158066364012550996100) (lf 117653516083230) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129753983254668) (lf 1144006672784883742) (lf 129753983254668) (lf 129753983254668)) (node (lf 999917328870719638) (lf 9371900862525073948744) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9372063017957968232630) (lf 127552744914956) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11476787339) (lf 95663954444323) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 6715389554328785485864) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 10403020812) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 7305658333195195957270) (lf 3162371) (lf 3162371))) (node (node (lf 47832447049751) (lf 117660831318102) (lf 47832447049751) (lf 47832447049751)) (node (lf 1613893) (lf 7896017206044386557996) (lf 1613893) (lf 1613893)) (node (lf 128108608430249) (lf 1130537658029604902) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424565) (lf 7305793449980110340134) (lf 3424565) (lf 3424565))) (node (node (lf 88859811120682653817520134) (lf 1135001672419213328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315431437) (lf 95665028595758) (lf 7315431437) (lf 7315431437)) (node (lf 16577880275) (lf 140753998143606) (lf 16577880275) (lf 16577880275)) (node (lf 3195253) (lf 9003074071839315427408) (lf 3195253) (lf 3195253)))) (node (node (node (lf 10000375941) (lf 139651063988254) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260774) (lf 95663954444318) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1549291054145634376) (lf 116555749523540) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905775554793) (lf 82472901722126) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 94567463469188) (lf 98962489499700) (lf 94567463469188) (lf 94567463469188)) (node (lf 1405189058262892584) (lf 7822230227550390878248) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 7315693637) (lf 16845537300) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 9002758795676143108132) (lf 3211529) (lf 3211529))) (node (node (lf 1269907) (lf 139646433230915) (lf 1269907) (lf 1269907)) (node (lf 14430052551) (lf 7896161321232462676012) (lf 14430052551) (lf 14430052551)) (node (lf 16040943787) (lf 15973179502) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 127556637229126) (lf 3547567) (lf 3547567))) (node (node (lf 22542605918217) (lf 1116991671687872528) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966907023) (lf 7822320306140008218676) (lf 14966907023) (lf 14966907023)) (node (lf 136905641320629) (lf 91268592222216) (lf 136905641320629) (lf 136905641320629)) (lf 3539325))) (node (node (node (lf 4764917767) (lf 1144006675268616232) (lf 4764917767) (lf 4764917767)) (node (lf 1482805) (lf 100062001020958) (lf 1482805) (lf 1482805)) (node (lf 1826971) (lf 1144031961552912470) (lf 1826971) (lf 1826971)) (node (lf 1711436586065756268) (lf 140747018272782) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 44531361898505) (lf 100062001127478) (lf 44531361898505) (lf 44531361898505)) (node (lf 2056363) (lf 900812291967615016) (lf 2056363) (lf 2056363)) (node (lf 7449944167) (lf 137998776074262) (lf 7449944167) (lf 7449944167)) (node (lf 3391773) (lf 1062939679261130788) (lf 3391773) (lf 3391773))) (node (node (lf 417827) (lf 1144052856904466556) (lf 417827) (lf 417827)) (node (lf 5436416069) (lf 1135001672419770412) (lf 5436416069) (lf 5436416069)) (node (lf 138554371768492) (lf 138005084799032) (lf 138554371768492) (lf 138554371768492)) (node (lf 3211609) (lf 891820483057057848) (lf 3211609) (lf 3211609))) (node (node (lf 127554691580068) (lf 1135017065582231568) (lf 127554691580068) (lf 127554691580068)) (node (lf 62127843385361) (lf 1135006070466150452) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298276040563618382004) (lf 891787497708126216) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 100066497314832)))) (node (node (node (node (lf 1204357) (lf 139651063988240) (lf 1204357) (lf 1204357)) (node (lf 11068316684945203691532) (lf 1135043453861691408) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1098999269653250196) (lf 9298122883533751631926) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775440087) (lf 1153003977374351372) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 9740205152082650513412) (lf 1135014320024813612) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339772796967) (lf 1144031961552699422) (lf 31339772796967) (lf 31339772796967)) (node (lf 843877) (lf 1130511267736879112) (lf 843877) (lf 843877)) (node (lf 141304358887647) (lf 9002947938064399990804) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12147925139) (lf 963886874261880899) (lf 12147925139) (lf 12147925139)) (node (lf 17114325175) (lf 9372062974519473537064) (lf 17114325175) (lf 17114325175)) (node (lf 1908841) (lf 1130538757407031332) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 107763280150566) (lf 3326247) (lf 3326247))) (node (node (lf 125906229502117) (lf 1116985074618007568) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476249747652) (lf 9150485876150976970798) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129856913489) (lf 1130538759688732742) (lf 62129856913489) (lf 62129856913489)) (node (lf 3260777) (lf 9002947964452679057476) (lf 3260777) (lf 3260777)))) (node (node (node (lf 2483101701) (lf 13087014942) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810447) (lf 900814488306286622) (lf 61026049810447) (lf 61026049810447)) (node (lf 9076798001593970114710) (lf 1117002666804510792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 17181016076) (lf 2039929) (lf 2039929))) (node (node (lf 1140957195) (lf 95668451278894) (lf 1140957195) (lf 1140957195)) (node (lf 135801968320663) (lf 9297933724652820332584) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892515) (lf 140747891376140) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 135249997512726) (lf 3227907) (lf 3227907))) (node (node (lf 12282159251) (lf 1135024766928781398) (lf 12282159251) (lf 12282159251)) (node (lf 125907571875973) (lf 9297969755648862617644) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835670185) (lf 1007672) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506487) (lf 1153035864956862502) (lf 3506487) (lf 3506487))) (node (node (lf 100616656707719) (lf 900815587817930768) (lf 100616656707719) (lf 100616656707719)) (node (lf 1495254455284170764) (lf 1116988373153480750) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 2007157) (lf 1152999579059339272) (lf 2007157) (lf 2007157)) (node (lf 3252619) (lf 1153055660864077932) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 819747502097350696) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 1144009971319816222) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549304248956256328) (lf 1117009263874408532) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 140754200477940) (lf 7231862345302922264590) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 25839664226315) (lf 1116991674574110772) (lf 25839664226315) (lf 25839664226315)) (node (lf 516139) (lf 9150395800859894513704) (lf 516139) (lf 516139)) (node (lf 6778560549) (lf 1130512368053829652) (lf 6778560549) (lf 6778560549)) (node (lf 3244303) (lf 107763145932836) (lf 3244303) (lf 3244303))) (node (node (lf 19059408916) (lf 138551552344176) (lf 19059408916) (lf 19059408916)) (node (lf 118210990497927) (lf 9298113870836938735660) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930661) (lf 16510050422) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293509) (lf 17181573200) (lf 3293509) (lf 3293509))) (node (node (lf 57727112241161) (lf 954863182198259728) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071971074081079438) (lf 9150485879449511854132) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 139104933028069) (lf 9002758780282980319240) (lf 139104933028069) (lf 139104933028069)) (lf 3441023))) (node (node (node (lf 11208302727) (lf 810742501865848876) (lf 11208302727) (lf 11208302727)) (node (lf 31339638464533) (lf 963880277192015902) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056395) (lf 138546787516512) (lf 2056395) (lf 2056395)) (node (lf 141304224719085) (lf 1153049057485979662) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1225023080250851340) (lf 107214598438966) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 499765) (lf 7896161319033439420456) (lf 499765) (lf 499765)) (node (lf 7986864231) (lf 1130533258909286422) (lf 7986864231) (lf 7986864231)) (node (lf 3522845) (lf 140748494667812) (lf 3522845) (lf 3522845))) (node (node (lf 1466531) (lf 98959536406544) (lf 1466531) (lf 1466531)) (node (lf 4899512329) (lf 6715425586424339398702) (lf 4899512329) (lf 4899512329)) (node (lf 62129856897071) (lf 891820488761327684) (lf 62129856897071) (lf 62129856897071)) (node (lf 3391835) (lf 1044949469739221048) (lf 3391835) (lf 3391835))) (node (node (lf 127554691563656) (lf 116555749425168) (lf 127554691563656) (lf 127554691563656)) (node (lf 14430150867) (lf 1144013269855240244) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 7305793433487435923464) (lf 2023543) (lf 2023543)) (lf 116553870237712)))) (node (node (node (node (lf 1204359) (lf 107213926793246) (lf 1204359) (lf 1204359)) (node (lf 11068532865973856010252) (lf 819747494782369822) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5839052823) (lf 1135007169977778230) (lf 5839052823) (lf 5839052823)) (node (lf 140204310421687) (lf 7231862344203410636812) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 13490004103) (lf 878300895061114926) (lf 13490004103) (lf 13490004103)) (node (lf 65424767508503) (lf 139646433230878) (lf 65424767508503) (lf 65424767508503)) (node (lf 942183) (lf 1130533257969762312) (lf 942183) (lf 942183)) (node (lf 9445881521099733975230) (lf 738672806019235862) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14295408773) (lf 116555749425219) (lf 14295408773) (lf 14295408773)) (node (lf 565315) (lf 7822203208151649861676) (lf 565315) (lf 565315)) (node (lf 66527500509225) (lf 91269867438118) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391789) (lf 134151559610406) (lf 3391789) (lf 3391789))) (node (node (lf 8412526037914533249156) (lf 810742494416699408) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044949476249731208) (lf 9150539919346505515054) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1657386792662171728) (lf 140751448006736) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3211631) (lf 1153055658179723332) (lf 3211631) (lf 3211631)))) (node (node (node (lf 4630618117) (lf 136350381572126) (lf 4630618117) (lf 4630618117)) (node (lf 11142328842320922066958) (lf 94565516541982) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6510272585) (lf 1135017065582559304) (lf 6510272585) (lf 6510272585)) (node (lf 66528440295481) (lf 140746884055052) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3020038157) (lf 1116999921649516590) (lf 3020038157) (lf 3020038157)) (node (lf 1107986125593821334) (lf 7379481348182792060968) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990851) (lf 1130512367651176462) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 1153030366324899862) (lf 3318163) (lf 3318163))) (node (node (lf 14429905047) (lf 13087146080) (lf 14429905047) (lf 14429905047)) (node (lf 8412670170696942895236) (lf 819749696624312364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9150634525732254580904) (lf 13288824902) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309881) (lf 13959299128) (lf 3309881) (lf 3309881))) (node (node (lf 127005338427527) (lf 95665028186128) (lf 127005338427527) (lf 127005338427527)) (node (lf 16040730823) (lf 9372062977818008420398) (lf 16040730823) (lf 16040730823)) (node (lf 66528305913909) (lf 666607515399782408) (lf 66528305913909) (lf 66528305913909)) (lf 3187075))) (node (node (node (lf 1006706695) (lf 963877533915988008) (lf 1006706695) (lf 1006706695)) (node (lf 7717969971) (lf 963869282075574302) (lf 7717969971) (lf 7717969971)) (node (lf 1827037) (lf 9372062998708729348180) (lf 1827037) (lf 1827037)) (node (lf 1024123) (lf 9529917454) (lf 1024123) (lf 1024123))) (node (node (lf 25840603750411) (lf 1144013269854871604) (lf 25840603750411) (lf 25840603750411)) (node (lf 1564851) (lf 7822239234749645635624) (lf 1564851) (lf 1564851)) (node (lf 15638241445) (lf 1130538756333289492) (lf 15638241445) (lf 15638241445)) (node (lf 3522833) (lf 129753378816036) (lf 3522833) (lf 3522833))) (node (node (lf 1288063580368977934) (lf 1135043456478969976) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1646665) (lf 9150548925446248644652) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 107762541953080) (lf 8389500973) (lf 8389500973)) (node (lf 3260743) (lf 135255768875116) (lf 3260743) (lf 3260743))) (node (node (lf 57728185999369) (lf 1116992771199516688) (lf 57728185999369) (lf 57728185999369)) (node (lf 1712209) (lf 954862084565925940) (lf 1712209) (lf 1712209)) (node (lf 136905641205941) (lf 108860778528776) (lf 136905641205941) (lf 136905641205941)) (lf 10938990608))) (node (node (node (lf 13355835527) (lf 954857684640038947) (lf 13355835527) (lf 13355835527)) (node (lf 93089501971846011145191444) (lf 1135017065582231582) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16913244372) (lf 1144052852273938528) (lf 16913244372) (lf 16913244372)) (node (lf 1153060609606975708) (lf 738671706507608084) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1543675923) (lf 1135007169977540662) (lf 1543675923) (lf 1543675923)) (node (lf 1024061) (lf 963862685677174824) (lf 1024061) (lf 1024061)) (node (lf 7986798631) (lf 140754333909014) (lf 7986798631) (lf 7986798631)) (node (lf 3473695) (lf 9002893903664964468772) (lf 3473695) (lf 3473695))) (node (node (lf 55528357437477) (lf 6442696720) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874249) (lf 810743597954924590) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503521126143666995246) (lf 1130531062973005892) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3375457) (lf 1108013059601662008) (lf 3375457) (lf 3375457))) (node (node (lf 3154468875) (lf 117654187327504) (lf 3154468875) (lf 3154468875)) (node (lf 1744981) (lf 7896107283534492270646) (lf 1744981) (lf 1744981)) (node (lf 69826975260759) (lf 7674737322161552801800) (lf 69826975260759) (lf 69826975260759)) (lf 6442737680))))) (node (node (node (node (node (lf 155653) (lf 13087146000) (lf 155653) (lf 155653)) (node (lf 15772000427) (lf 7516979216) (lf 15772000427) (lf 15772000427)) (node (lf 134704470319301) (lf 954863184077553718) (lf 134704470319301) (lf 134704470319301)) (node (lf 113038991888536552793096246) (lf 1153049057083326472) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1122313) (lf 94564442988588) (lf 1122313) (lf 1122313)) (node (lf 134702322573477) (lf 1117009263874179102) (lf 134702322573477) (lf 134702322573477)) (node (lf 8523604055) (lf 738675560167014408) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529086) (lf 9076536755975767752724) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1220629) (lf 963880284506996808) (lf 1220629) (lf 1220629)) (node (lf 4228243487) (lf 92366493712424) (lf 4228243487) (lf 4228243487)) (node (lf 15638257831) (lf 16845668388) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 1153030367264423972) (lf 3260709) (lf 3260709))) (node (node (lf 88255274414891845003001860) (lf 783718697226534928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035271) (lf 7896026214343152943150) (lf 128107132035271) (lf 128107132035271)) (node (lf 17114718439) (lf 1130538759554515012) (lf 17114718439) (lf 17114718439)) (node (lf 3539297) (lf 8560181070686570725444) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597579) (lf 109962102112286) (lf 1597579) (lf 1597579)) (node (lf 95119165653132) (lf 92366493253662) (lf 95119165653132) (lf 95119165653132)) (node (lf 135804653068487) (lf 7896161336625625464904) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805189939383) (lf 9395699724) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1006739467) (lf 954870335063883822) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 1144050653250650142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 666609718919331852) (lf 1925349) (lf 1925349)) (node (lf 17249067257) (lf 9002749780780306956310) (lf 17249067257) (lf 17249067257))) (node (node (lf 30238650327059) (lf 1144030862041055299) (lf 30238650327059) (lf 30238650327059)) (node (lf 1630403) (lf 9371729710346070769708) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205353373736) (lf 1130512369261789222) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3457327) (lf 1044926379994841126) (lf 3457327) (lf 3457327))) (node (node (lf 56628540203047) (lf 94564442800144) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315529797) (lf 9150548926545760272430) (lf 7315529797) (lf 7315529797)) (node (lf 111830139851395719213236274) (lf 1130537662727225452) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3482023) (lf 9003056057440805912656) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 138551552344094) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971407) (lf 819750793317302302) (lf 131403384971407) (lf 131403384971407)) (node (lf 8120868937) (lf 9150548947436481200212) (lf 8120868937) (lf 8120868937)) (node (lf 8121032761) (lf 81373390077966) (lf 8121032761) (lf 8121032761))) (node (node (lf 9463480452) (lf 819754099167117364) (lf 9463480452) (lf 9463480452)) (node (lf 66524279119913) (lf 9297942731852075089960) (lf 66524279119913) (lf 66524279119913)) (node (lf 7852597349) (lf 747682760227078164) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 7231871364596804927524) (lf 3514795) (lf 3514795))) (node (node (lf 1237129) (lf 138546787385411) (lf 1237129) (lf 1237129)) (node (lf 12027736542807803314182) (lf 900814489917128748) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726091) (lf 16846225512) (lf 15906726091) (lf 15906726091)) (node (lf 3506491) (lf 2097208) (lf 3506491) (lf 3506491))) (node (node (lf 8486322024707295297670) (lf 954862082686615568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624729743) (lf 819754094670823476) (lf 13624729743) (lf 13624729743)) (node (lf 112434676557187076642734132) (lf 7231862342004387381256) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3441021))) (node (node (node (lf 2617368583) (lf 1116985077504344104) (lf 2617368583) (lf 2617368583)) (node (lf 16308953267) (lf 1144013269854748702) (lf 16308953267) (lf 16308953267)) (node (lf 1827027) (lf 1144031961552781398) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 134149948997646) (lf 2056435) (lf 2056435))) (node (node (lf 95667109314694) (lf 963877534855512118) (lf 95667109314694) (lf 95667109314694)) (node (lf 1466523) (lf 7822320299542938452008) (lf 1466523) (lf 1466523)) (node (lf 16443547813) (lf 10403102742) (lf 16443547813) (lf 16443547813)) (node (lf 3277079) (lf 882795691481956388) (lf 3277079) (lf 3277079))) (node (node (lf 303139) (lf 1144050657881211000) (lf 303139) (lf 303139)) (node (lf 7047028807) (lf 1135001672419639340) (lf 7047028807) (lf 7047028807)) (node (lf 130307833233580) (lf 138004279394360) (lf 130307833233580) (lf 130307833233580)) (node (lf 3457357) (lf 135256305746036) (lf 3457357) (lf 3457357))) (node (node (lf 128104447402121) (lf 109957605818384) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965201) (lf 9371909858729212428340) (lf 7583965201) (lf 7583965201)) (node (lf 134705544077493) (lf 135249057988616) (lf 134705544077493) (lf 134705544077493)) (lf 95668450738192)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138551552344080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 136347495825424) (lf 1417261) (lf 1417261)) (node (lf 990909030104334484) (lf 963870382258569270) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204444672231) (lf 81373255860236) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 9740061023700435124228) (lf 1116987276527599660) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 134152566751380) (lf 117655261069342) (lf 134152566751380) (lf 134152566751380)) (node (lf 17114587351) (lf 16845438984) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953199) (lf 7674728321559367811092) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 5704425477) (lf 1144024264971190339) (lf 5704425477) (lf 5704425477)) (node (lf 1564847) (lf 1134999473396514856) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 891802896575283236) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 9076897052742051069988) (lf 3211559) (lf 3211559))) (node (node (lf 99517145063557) (lf 963862685005709328) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912455598217) (lf 9297978763947629002798) (lf 114912455598217) (lf 114912455598217)) (node (lf 1144045712696983726) (lf 1130531063107223622) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3342691) (lf 1153030369411907652) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1089541) (lf 6442737694) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 783720896249823262) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 963880278936961096) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9150697582724241866934) (lf 129751768203276) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13624270987) (lf 95668451147822) (lf 13624270987) (lf 13624270987)) (node (lf 135801968418967) (lf 7379472340983537303592) (lf 135801968418967) (lf 135801968418967)) (node (lf 1925351) (lf 9396248588) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 10066788374) (lf 3187075) (lf 3187075))) (node (node (lf 10256777031044682629126) (lf 1117010363385823299) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5704851525) (lf 810742497369554988) (lf 5704851525) (lf 5704851525)) (node (lf 136904835899593) (lf 1130538757541249062) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359031) (lf 1153029267886997542) (lf 3359031) (lf 3359031))) (node (node (lf 100617059377319) (lf 1144008871808172048) (lf 100617059377319) (lf 100617059377319)) (node (lf 1495254455284219972) (lf 1116988373153349678) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 16577880243) (lf 76974940848136) (lf 16577880243) (lf 16577880243)) (node (lf 3277173) (lf 1153051260938453072) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11074117765) (lf 774711505823563816) (lf 11074117765) (lf 11074117765)) (node (lf 1071952929991475342) (lf 95665028186142) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1549304248956272724) (lf 1117009263874277460) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 141303956300009) (lf 6125057700878335901710) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11543879812) (lf 107214464090164) (lf 11543879812) (lf 11543879812)) (node (lf 516157) (lf 7896017203845363302440) (lf 516157) (lf 516157)) (node (lf 7315693605) (lf 85222083723284) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 9076545771971115532324) (lf 3260681) (lf 3260681))) (node (node (lf 1269899) (lf 139651063988320) (lf 1269899) (lf 1269899)) (node (lf 15503794375) (lf 954857685445673004) (lf 15503794375) (lf 15503794375)) (node (lf 9224444023324234301610) (lf 16846274670) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178821) (lf 17181491270) (lf 3178821) (lf 3178821))) (node (node (lf 57727112241189) (lf 1135006070465789968) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040648847) (lf 7896107282434980642868) (lf 16040648847) (lf 16040648847)) (node (lf 139104664576213) (lf 7231871349203642138632) (lf 139104664576213) (lf 139104664576213)) (lf 3359103))) (node (node (node (lf 4765048839) (lf 1144021519011135528) (lf 4765048839) (lf 4765048839)) (node (lf 31339638579237) (lf 100063074762782) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728715) (lf 9372062999808240975958) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347516) (lf 7674728318260832927758) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 44531361882121) (lf 107214598307894) (lf 44531361882121) (lf 44531361882121)) (node (lf 2056347) (lf 9150485872852442087464) (lf 2056347) (lf 2056347)) (node (lf 7986815079) (lf 1130511268676403222) (lf 7986815079) (lf 7986815079)) (node (lf 3440925) (lf 1071946878650089508) (lf 3440925) (lf 3440925))) (node (node (lf 1351843) (lf 92361661333520) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 1144008871808729132) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 135250333057080) (lf 1957999) (lf 1957999)) (node (lf 3277145) (lf 140750642249784) (lf 3277145) (lf 3277145))) (node (node (lf 1044928033423917192) (lf 1144024264971190288) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192721) (lf 1144013269855109172) (lf 62128917192721) (lf 62128917192721)) (node (lf 9150688575524852891828) (lf 936823494652919816) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 109955995164688)))) (node (node (node (node (lf 1335429) (lf 92369915805726) (lf 1335429) (lf 1335429)) (node (lf 11068532865973856059428) (lf 1144050653250650128) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1761367) (lf 9371909859828724056118) (lf 1761367) (lf 1761367)) (node (lf 136905775440055) (lf 6125057699778824273932) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 9740205152083120300038) (lf 1144008874291871788) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 31339772796951) (lf 7516979230) (lf 31339772796951) (lf 31339772796951)) (node (lf 876645) (lf 1130512367248523272) (lf 876645) (lf 876645)) (node (lf 141304358887615) (lf 1153035863748902932) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14295408787) (lf 963886881576763476) (lf 14295408787) (lf 14295408787)) (node (lf 17114325167) (lf 9372080988917983051816) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642313) (lf 140748495216676) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424553) (lf 108862791794726) (lf 3424553) (lf 3424553))) (node (node (lf 6641602578041397330052) (lf 1134999473395925008) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 936859236700815496) (lf 7896161322331974303790) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129722695761) (lf 140750776918086) (lf 62129722695761) (lf 62129722695761)) (node (lf 3309929) (lf 1153035866970128452) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630585349) (lf 10939662366) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 954857684640038942) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510272597) (lf 1135017065582428232) (lf 6510272597) (lf 6510272597)) (node (lf 8121147509) (lf 882782497342423052) (lf 8121147509) (lf 8121147509))) (node (node (lf 1140957189) (lf 95665028358190) (lf 1140957189) (lf 1140957189)) (node (lf 855784546461073558) (lf 9371720700947792756776) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990891) (lf 10403037198) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 17181098006) (lf 3260675) (lf 3260675))) (node (node (lf 14429642899) (lf 1144031961552699459) (lf 14429642899) (lf 14429642899)) (node (lf 1026937276696404162) (lf 9371756731943835041836) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1117020816129425608) (lf 2056248) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178809) (lf 1153049059096592422) (lf 3178809) (lf 3178809))) (node (node (lf 127005875314855) (lf 954858784151683088) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027415751) (lf 1135002771931398190) (lf 14027415751) (lf 14027415751)) (node (lf 68727329415221) (lf 6051198663690790535176) (lf 68727329415221) (lf 68727329415221)) (node (lf 3342711) (lf 1153056760509939822) (lf 3342711) (lf 3342711)))) (node (node (node (lf 13221798021) (lf 900827139132686376) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 819754091852234782) (lf 1466419) (lf 1466419)) (node (lf 778315) (lf 1135023662652325972) (lf 778315) (lf 778315)) (node (lf 136905708437736) (lf 7305649321597894688782) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 17043571204103) (lf 1135006073083625524) (lf 17043571204103) (lf 17043571204103)) (node (lf 1007679) (lf 9297969753449839362088) (lf 1007679) (lf 1007679)) (node (lf 15906709733) (lf 1130531059751780372) (lf 15906709733) (lf 15906709733)) (node (lf 3375377) (lf 108862657576996) (lf 3375377) (lf 3375377))) (node (node (lf 19059408908) (lf 139648916504688) (lf 19059408908) (lf 19059408908)) (node (lf 15503909063) (lf 9371900847131911159852) (lf 15503909063) (lf 15503909063)) (node (lf 8389533805) (lf 16846340214) (lf 8389533805) (lf 8389533805)) (node (lf 3342661) (lf 130857453863016) (lf 3342661) (lf 3342661))) (node (node (lf 31338833158153) (lf 963870381587218448) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978771065159822) (lf 9298059832039456702516) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104933028053) (lf 1153012773199069192) (lf 139104933028053) (lf 139104933028053)) (lf 3473791))) (node (node (node (lf 13355786375) (lf 819749701120606252) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864357) (lf 109957605818398) (lf 64325255864357) (lf 64325255864357)) (node (lf 1663131) (lf 139646433362016) (lf 1663131) (lf 1663131)) (node (lf 141304224653533) (lf 6051207677487115059220) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1225023080250851336) (lf 1116992774085738550) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 8389107765) (lf 954855486422417448) (lf 8389107765) (lf 8389107765)) (node (lf 7449927751) (lf 1130537656955863062) (lf 7449927751) (lf 7449927751)) (node (lf 3359007) (lf 7305793448880598712356) (lf 3359007) (lf 3359007))) (node (node (lf 1351717) (lf 109955994861584) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 7822230230848925761582) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574767) (lf 1130512371275055172) (lf 69826572574767) (lf 69826572574767)) (node (lf 3490139) (lf 1098992666072973368) (lf 3490139) (lf 3490139))) (node (node (lf 1400875) (lf 1117009263874179088) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 9372062981116543303732) (lf 14295916691) (lf 14295916691)) (node (lf 69827109511255) (lf 7674728314962298044424) (lf 69827109511255) (lf 69827109511255)) (lf 116561319460880)))) (node (node (node (node (lf 1335431) (lf 95668450738206) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 900812289282998302) (lf 95119232770189) (lf 95119232770189)) (node (lf 7986667543) (lf 1144014369366736950) (lf 7986667543) (lf 7986667543)) (node (lf 135805995245751) (lf 7305649320498383061004) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11342520453) (lf 819750800632234030) (lf 11342520453) (lf 11342520453)) (node (lf 30239992635415) (lf 136347495825438) (lf 30239992635415) (lf 30239992635415)) (node (lf 843843) (lf 1130534357481406472) (lf 843843) (lf 843843)) (node (lf 9445881521099197104318) (lf 7231862349700968775702) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14295670933) (lf 116561319690324) (lf 14295670933) (lf 14295670933)) (node (lf 581699) (lf 7895990184446622285868) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820872) (lf 137999849816102) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457325) (lf 135251071254566) (lf 3457325) (lf 3457325))) (node (node (lf 8412526040113556504708) (lf 819749693805658128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 9298113871936450363438) (lf 1663051) (lf 1663051)) (node (lf 1657386792662138960) (lf 1130534363923857512) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3285391) (lf 8560226107782356140102) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 136347495456798) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 1116987273641295902) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8120967255) (lf 1144024264971518024) (lf 8120967255) (lf 8120967255)) (node (lf 8121147449) (lf 1153035863212032012) (lf 8121147449) (lf 8121147449))) (node (node (lf 3020005381) (lf 1135002774548742190) (lf 3020005381) (lf 3020005381)) (node (lf 1107989974220062870) (lf 7822203205952626606120) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990819) (lf 140747891392526) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 9002947939163911618582) (lf 3326211) (lf 3326211))) (node (node (lf 118209782145171) (lf 136347495694403) (lf 118209782145171) (lf 118209782145171)) (node (lf 1026937276495052932) (lf 819749697698054188) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1117020816129196200) (lf 16845946950) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3326265) (lf 15570108472) (lf 3326265) (lf 3326265))) (node (node (lf 6715398561535624495238) (lf 1116988373152940048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027382927) (lf 9372080992216517935150) (lf 14027382927) (lf 14027382927)) (node (lf 68727329300533) (lf 6124994647185017716744) (lf 68727329300533) (lf 68727329300533)) (lf 3219847))) (node (node (node (lf 1543577607) (lf 92369916264488) (lf 1543577607) (lf 1543577607)) (node (lf 12282405043) (lf 98962489376798) (lf 12282405043) (lf 12282405043)) (node (lf 1810643) (lf 9372081013107238862932) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 108861181181966) (lf 1040507) (lf 1040507))) (node (node (lf 25840603750407) (lf 1144021519816441908) (lf 25840603750407) (lf 25840603750407)) (node (lf 1564843) (lf 819747497601056808) (lf 1564843) (lf 1564843)) (node (lf 16443613413) (lf 738675561106538518) (lf 16443613413) (lf 16443613413)) (node (lf 3195157) (lf 130852890460196) (lf 3195157) (lf 3195157))) (node (node (lf 1288081172555022350) (lf 1135043453861691459) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4899528773) (lf 9298122878036193493036) (lf 4899528773) (lf 4899528773)) (node (lf 139104127639725) (lf 138001863180344) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293511) (lf 17181802604) (lf 3293511) (lf 3293511))) (node (node (lf 10920940896786378440740) (lf 1135007169977434128) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6510223433) (lf 9371900851529957670964) (lf 6510223433) (lf 6510223433)) (node (lf 136905641074869) (lf 114358336749576) (lf 136905641074869) (lf 136905641074869)) (lf 4496539664))) (node (node (node (lf 11208417415) (lf 954857689941966892) (lf 11208417415) (lf 11208417415)) (node (lf 93091568025198314593337380) (lf 1144024264971190302) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1826911) (lf 1135043453861691504) (lf 1826911) (lf 1826911)) (node (lf 1153060609606910172) (lf 7231862348601457147924) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12013707411) (lf 1144014371850010678) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 963862686750916648) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 747687708499165220) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 9076680879959936892964) (lf 3490079) (lf 3490079))) (node (node (lf 29140078338053) (lf 7516438544) (lf 29140078338053) (lf 29140078338053)) (node (lf 7047028745) (lf 9150395804158429397038) (lf 7047028745) (lf 7047028745)) (node (lf 13503584177088541540398) (lf 1130533261996294212) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3408225) (lf 140753058463800) (lf 3408225) (lf 3408225))) (node (node (lf 7181033515) (lf 117655261069328) (lf 7181033515) (lf 7181033515)) (node (lf 7852433477) (lf 900819987475267638) (lf 7852433477) (lf 7852433477)) (node (lf 65428660084791) (lf 8560181037701221892104) (lf 65428660084791) (lf 65428660084791)) (lf 10939531280))))) (node (node (node (node (node (lf 155655) (lf 136350381572112) (lf 155655) (lf 155655)) (node (lf 11745452171) (lf 136347495694352) (lf 11745452171) (lf 11745452171)) (node (lf 134705007206597) (lf 9150539923744552026166) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672243) (lf 1153055654153191432) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 22541129293831) (lf 107213927219244) (lf 22541129293831) (lf 22541129293831)) (node (lf 134702322458773) (lf 1135023662652096542) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376054815) (lf 1130493675550572552) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902398014) (lf 91269397528596) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3556941843) (lf 109964249923656) (lf 3556941843) (lf 3556941843)) (node (lf 8523341871) (lf 1116985074618466344) (lf 8523341871) (lf 8523341871)) (node (lf 16577847527) (lf 137999715598372) (lf 16577847527) (lf 16577847527)) (node (lf 3309861) (lf 9076843009546522525732) (lf 3309861) (lf 3309861))) (node (node (lf 99517413531813) (lf 819747494782369808) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614601) (lf 819750796135940142) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203773452463) (lf 140750642700356) (lf 140203773452463) (lf 140203773452463)) (node (lf 3162467) (lf 8707755023276515573828) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1335443) (lf 109964249595934) (lf 1335443) (lf 1335443)) (node (lf 129753983303844) (lf 1116985074618007582) (lf 129753983303844) (lf 129753983303844)) (node (lf 135804116066455) (lf 954873079682203720) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372063017957968363734) (lf 107761535320076) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 9597722763) (lf 963865983540641827) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730988573316399126) (lf 1144052852273938462) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990885) (lf 738675560435449868) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 9076536757075279380502) (lf 17249050873) (lf 17249050873))) (node (node (lf 47830836371475) (lf 1144030866671910996) (lf 47830836371475) (lf 47830836371475)) (node (lf 1663171) (lf 7379508371979579588652) (lf 1663171) (lf 1663171)) (node (lf 136904835915977) (lf 1130531060959739942) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506479) (lf 1098969576328593446) (lf 3506479) (lf 3506479))) (node (node (lf 88858040197222780681601030) (lf 94565516541968) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436383245) (lf 9298122879135705120814) (lf 5436383245) (lf 5436383245)) (node (lf 16577896691) (lf 1130538762373087342) (lf 16577896691) (lf 16577896691)) (node (lf 3539313) (lf 9076843033735778336848) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11074084997) (lf 139648916504606) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 954858784151683102) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120967241) (lf 9298122900026426048596) (lf 8120967241) (lf 8120967241)) (node (lf 13872496543863466164280) (lf 7674512145478718750734) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 94567463469188) (lf 954862087988478004) (lf 94567463469188) (lf 94567463469188)) (node (lf 11511308765289750364200) (lf 9371729708147047514152) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 7047258181) (lf 1130494775867523092) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 7305658340891777351716) (lf 3383707) (lf 3383707))) (node (node (lf 1220745) (lf 138551552344160) (lf 1220745) (lf 1220745)) (node (lf 98531217821732469624815622) (lf 9150485875051465343020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 15838961772) (lf 15906726059) (lf 15906726059)) (node (lf 3522875) (lf 114362363281476) (lf 3522875) (lf 3522875))) (node (node (lf 1384489) (lf 98962489376784) (lf 1384489) (lf 1384489)) (node (lf 16040681615) (lf 819754095744565300) (lf 16040681615) (lf 16040681615)) (node (lf 139104933028083) (lf 9002749773083725561864) (lf 139104933028083) (lf 139104933028083)) (lf 3473789))) (node (node (node (lf 4764852231) (lf 1134999476013858856) (lf 4764852231) (lf 4764852231)) (node (lf 16308920467) (lf 900819985864507422) (lf 16308920467) (lf 16308920467)) (node (lf 1827019) (lf 1117010363386036310) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 135249460641806) (lf 2056427) (lf 2056427))) (node (node (lf 9346855575561) (lf 100062001020963) (lf 9346855575561) (lf 9346855575561)) (node (lf 2056371) (lf 7896107275837910876200) (lf 2056371) (lf 2056371)) (node (lf 15369543845) (lf 16845553686) (lf 15369543845) (lf 15369543845)) (node (lf 3326231) (lf 891802890870915108) (lf 3326231) (lf 3326231))) (node (node (lf 319523) (lf 1144052854756982908) (lf 319523) (lf 319523)) (node (lf 4899528713) (lf 1144008871808598060) (lf 4899528713) (lf 4899528713)) (node (lf 138554371817644) (lf 138004547862584) (lf 138554371817644) (lf 138554371817644)) (node (lf 3490125) (lf 17181868148) (lf 3490125) (lf 3490125))) (node (node (lf 128104447385737) (lf 109958679560208) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192777) (lf 98963563479092) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298276040563618513108) (lf 17180983304) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 107214061027344)))) (node (node (node (node (lf 1106053) (lf 139648916504592) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 138546787516432) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098999269653364884) (lf 963870383332311094) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204444672215) (lf 6051207673089068548108) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 9740205138888510980100) (lf 1116999921515298860) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134152566636692) (lf 1117010363385823262) (lf 134152566636692) (lf 134152566636692)) (node (lf 2089183) (lf 137997836550152) (lf 2089183) (lf 2089183)) (node (lf 141304358953183) (lf 1153029266679037972) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 5704687637) (lf 1144024269602144328) (lf 5704687637) (lf 5704687637)) (node (lf 2089151) (lf 1144006672785473576) (lf 2089151) (lf 2089151)) (node (lf 16577781927) (lf 1130512369127571492) (lf 16577781927) (lf 16577781927)) (node (lf 3260711) (lf 1153055656032239652) (lf 3260711) (lf 3260711))) (node (node (lf 125906229469349) (lf 92365419511824) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595131529) (lf 9371765740242601426990) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856946281) (lf 1130533262130511942) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178857) (lf 8560226106682844512324) (lf 3178857) (lf 3178857)))) (node (node (node (lf 872488965) (lf 10939531294) (lf 872488965) (lf 872488965)) (node (lf 25841409253391) (lf 810742494416699422) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108003719927611542) (lf 9150548940839411433544) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372063017957162926262) (lf 130851279847436) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7453250302387237781643) (lf 95663954616366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015642742935) (lf 774711501327269928) (lf 105015642742935) (lf 105015642742935)) (node (lf 1990887) (lf 16845471756) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 127553416003606) (lf 3195139) (lf 3195139))) (node (node (lf 10256777044238822162438) (lf 1117010368419266646) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 97926681115941660810297348) (lf 810742498443296812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835899561) (lf 140748629434406) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408183) (lf 1153030367398641702) (lf 3408183) (lf 3408183))) (node (node (lf 96218610196615) (lf 810743593928343568) (lf 96218610196615) (lf 96218610196615)) (node (lf 1495239061718728716) (lf 1135002771931267118) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16309182643) (lf 1152998479547695112) (lf 16309182643) (lf 16309182643)) (node (lf 3309941) (lf 9076897076931306881104) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13221601413) (lf 783718705078321192) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260750) (lf 1116988373152940062) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1549304248285167688) (lf 1135023662652194900) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 141303956283625) (lf 90169483231246) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1171471) (lf 98966986162228) (lf 1171471) (lf 1171471)) (node (lf 499755) (lf 810740298346299432) (lf 499755) (lf 499755)) (node (lf 7852564549) (lf 137998641856532) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 1153012775078117412) (lf 3293449) (lf 3293449))) (node (node (lf 156134677839884) (lf 136352529055856) (lf 156134677839884) (lf 156134677839884)) (node (lf 13490512007) (lf 954857686519414828) (lf 13490512007) (lf 13490512007)) (node (lf 1941613) (lf 16375832692) (lf 1941613) (lf 1941613)) (node (lf 3195205) (lf 127557308317776) (lf 3195205) (lf 3195205))) (node (node (lf 31338833174537) (lf 1144013269854748688) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978771065159878) (lf 900818887963639860) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 139104664576181) (lf 7305658325498614562824) (lf 139104664576181) (lf 139104664576181)) (lf 3383707))) (node (node (node (lf 9597689991) (lf 783720904101576748) (lf 9597689991) (lf 9597689991)) (node (lf 64324987412517) (lf 1116992771199516702) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056403) (lf 9372081014206750490710) (lf 2056403) (lf 2056403)) (node (lf 1711436586065756220) (lf 8560226076996030562318) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1224988445433233416) (lf 100066497790006) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1126004372394033306) (lf 9298059825442386935848) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 7047274567) (lf 1130512368188047382) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 1098968476816965668) (lf 3473693) (lf 3473693))) (node (node (lf 1368227) (lf 94560953024528) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 9298276000423524368428) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574827) (lf 138005219033144) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342681) (lf 1044943972181000248) (lf 3342681) (lf 3342681))) (node (node (lf 1044928033423917192) (lf 963886874261880848) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712328) (lf 1116991671688364084) (lf 1712328) (lf 1712328)) (node (lf 9298262528114529304756) (lf 1098953083654176776) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 109964249595920)))) (node (node (node (node (lf 1597573) (lf 107213658325022) (lf 1597573) (lf 1597573)) (node (lf 11068532857727317475340) (lf 1144052852273938448) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7986667603) (lf 100063075106870) (lf 7986667603) (lf 7986667603)) (node (lf 136905775308983) (lf 90169349013516) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 9740205152083120300036) (lf 1144021519279570988) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 31339772698647) (lf 136347495694366) (lf 31339772698647) (lf 31339772698647)) (node (lf 942181) (lf 1130517864806744072) (lf 942181) (lf 942181)) (node (lf 9445881521099734106334) (lf 6125057705276382412822) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 117110136283283) (lf 116559172075604) (lf 117110136283283) (lf 117110136283283)) (node (lf 2105535) (lf 6641611587432091074604) (lf 2105535) (lf 2105535)) (node (lf 66528037642281) (lf 11141341222) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326251) (lf 114360350015526) (lf 3326251) (lf 3326251))) (node (node (lf 8412526040113757855906) (lf 1144006672784883728) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1044945627757707400) (lf 954858784957300782) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13577312605488510992464) (lf 140754334302278) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3342697) (lf 1153049061109858372) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1409392645) (lf 7516741662) (lf 1409392645) (lf 1409392645)) (node (lf 11142112669538808283150) (lf 963864884028997662) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5839167561) (lf 1144024264971386952) (lf 5839167561) (lf 5839167561)) (node (lf 66528440393785) (lf 1062926485121597452) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3020038157) (lf 107214061568046) (lf 3020038157) (lf 3020038157)) (node (lf 1107989974220161190) (lf 6641611585233067819048) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925315) (lf 16845488142) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 7674728322658879438870) (lf 3285391) (lf 3285391))) (node (node (lf 12282159239) (lf 1144031966183538774) (lf 12282159239) (lf 12282159239)) (node (lf 954873085387358340) (lf 7822239236948668891180) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1117020816129425576) (lf 13154607172) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3211577) (lf 13153894456) (lf 3211577) (lf 3211577))) (node (node (lf 100617059360903) (lf 963865983540641808) (lf 100617059360903) (lf 100617059360903)) (node (lf 16040730827) (lf 1144009971320356910) (lf 16040730827) (lf 16040730827)) (node (lf 68727597867093) (lf 6124985639985762959368) (lf 68727597867093) (lf 68727597867093)) (lf 3424633))) (node (node (node (lf 7231862348606289805445) (lf 954855485616750627) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3691421747) (lf 900818886352863262) (lf 3691421747) (lf 3691421747)) (node (lf 1007711) (lf 1144030862041284692) (lf 1007711) (lf 1007711)) (node (lf 140754200477928) (lf 8560027918612425900046) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 25839664226311) (lf 1135006070465912884) (lf 25839664226311) (lf 25839664226311)) (node (lf 417835) (lf 9371756729744811786280) (lf 417835) (lf 417835)) (node (lf 16443580645) (lf 1130533258775068692) (lf 16443580645) (lf 16443580645)) (node (lf 3408145) (lf 114360215797796) (lf 3408145) (lf 3408145))) (node (node (lf 156134677839884) (lf 139646433361987) (lf 156134677839884) (lf 156134677839884)) (node (lf 14430036103) (lf 963864884700430380) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930605) (lf 2097307) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162439) (lf 135255500439656) (lf 3162439) (lf 3162439))) (node (node (lf 57728185999397) (lf 100062001020944) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071978771065127054) (lf 9371846808334429126708) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 139104933028021) (lf 9127264264) (lf 139104933028021) (lf 139104933028021)) (lf 3506559))) (node (node (node (lf 10134610055) (lf 878301994438541356) (lf 10134610055) (lf 10134610055)) (node (lf 64325255864341) (lf 109958679560222) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956932425629850) (lf 1135043453861691488) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104664527069) (lf 6125057704176870785044) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1225023080250834952) (lf 1116999922186387510) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 499757) (lf 954855487496159272) (lf 499757) (lf 499757)) (node (lf 7449927719) (lf 1107970730551590934) (lf 7449927719) (lf 7449927719)) (node (lf 3408159) (lf 8560172045895129923620) (lf 3408159) (lf 3408159))) (node (node (lf 29140078370853) (lf 116553869934608) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047094345) (lf 7896017207143898185774) (lf 7047094345) (lf 7047094345)) (node (lf 69826438324271) (lf 1130517868833275972) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539291) (lf 1107999865461932088) (lf 3539291) (lf 3539291))) (node (node (lf 3154485291) (lf 1135023662652096528) (lf 3154485291) (lf 3154485291)) (node (lf 16309215443) (lf 9372080995515052818484) (lf 16309215443) (lf 16309215443)) (node (lf 69827109511223) (lf 8560172030501967134728) (lf 69827109511223) (lf 69827109511223)) (lf 117653516083216)))) (node (node (node (node (lf 1597575) (lf 107214061027358) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 954855485616750622) (lf 130303739125925) (lf 130303739125925)) (node (lf 65427317907479) (lf 1116992771199991862) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204310323415) (lf 9076536751577721241612) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 13490004101) (lf 900815593925050414) (lf 13490004101) (lf 13490004101)) (node (lf 65424633258007) (lf 138546787516446) (lf 65424633258007) (lf 65424633258007)) (node (lf 942147) (lf 1130537656016338952) (lf 942147) (lf 942147)) (node (lf 9408965512754617893054) (lf 7305649325995941199894) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 117110136283269) (lf 1117009263874179139) (lf 117110136283269) (lf 117110136283269)) (node (lf 614467) (lf 783720899605282860) (lf 614467) (lf 614467)) (node (lf 108807456308923179341512744) (lf 882796796832153638) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506477) (lf 17181229094) (lf 3506477) (lf 3506477))) (node (node (lf 1368103) (lf 900814488306286608) (lf 1368103) (lf 1368103)) (node (lf 876619) (lf 9371900848231422787630) (lf 876619) (lf 876619)) (node (lf 1657386792527921232) (lf 1130537662458789992) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3375473) (lf 8707800060372300988486) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630683653) (lf 136352529055774) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 1135001672419213342) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120885321) (lf 9298276015816687157320) (lf 8120885321) (lf 8120885321)) (node (lf 8121131113) (lf 9003056020057410568204) (lf 8121131113) (lf 8121131113))) (node (node (lf 106501) (lf 1135014320159031342) (lf 106501) (lf 106501)) (node (lf 31339772813353) (lf 783718700582027304) (lf 31339772813353) (lf 31339772813353)) (node (lf 8929278100447367282850) (lf 1130485979774369812) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 1153035863883120662) (lf 3350935) (lf 3350935))) (node (node (lf 963870385950048390) (lf 136352529055840) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630279) (lf 9150404810258172526636) (lf 1630279) (lf 1630279)) (node (lf 1117020815994978472) (lf 13959913552) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3359035) (lf 15972810808) (lf 3359035) (lf 3359035))) (node (node (lf 8486322024707362447522) (lf 1135002771930857488) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16040845521) (lf 7379517383576880857140) (lf 16040845521) (lf 16040845521)) (node (lf 68727329169461) (lf 82472499068936) (lf 68727329169461) (lf 68727329169461)) (lf 3375485))) (node (node (node (lf 2617319431) (lf 107213658783784) (lf 2617319431) (lf 2617319431)) (node (lf 12148170899) (lf 98963563118622) (lf 12148170899) (lf 12148170899)) (node (lf 1810635) (lf 117655261151318) (lf 1810635) (lf 1810635)) (node (lf 1007731) (lf 114358739402766) (lf 1007731) (lf 1007731))) (node (node (lf 9961448974183116652550) (lf 900827140072210486) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1564827) (lf 819747498674798632) (lf 1564827) (lf 1564827)) (node (lf 15906676933) (lf 1130493676490096662) (lf 15906676933) (lf 15906676933)) (node (lf 3277077) (lf 134151425392676) (lf 3277077) (lf 3277077))) (node (node (lf 1288081174635470870) (lf 1135043458626453624) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 57729259987013) (lf 9371909854331165917228) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127590573) (lf 108862053597240) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342663) (lf 134156391448686) (lf 3342663) (lf 3342663))) (node (node (lf 10920940896786378424328) (lf 1144014369366392848) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 7583965257) (lf 963869282746941492) (lf 7583965257) (lf 7583965257)) (node (lf 139104664461525) (lf 127552476479496) (lf 139104664461525) (lf 139104664461525)) (lf 13086474256))) (node (node (node (lf 13355901063) (lf 963864884028997667) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337364) (lf 963886874261880862) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510338135) (lf 1144050653250650224) (lf 6510338135) (lf 6510338135)) (node (lf 1139548161054703836) (lf 7305649324896429572116) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14161191059) (lf 1144021519950659638) (lf 14161191059) (lf 14161191059)) (node (lf 4228309039) (lf 9150548923247225389096) (lf 4228309039) (lf 4228309039)) (node (lf 16040927463) (lf 1130494776941264932) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 1153029267752779812) (lf 3522847) (lf 3522847))) (node (node (lf 55528894341157) (lf 136347495153680) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614661) (lf 9297969756748374245422) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718443) (lf 1130534361507938372) (lf 17114718443) (lf 17114718443)) (node (lf 3473761) (lf 140753326932024) (lf 3473761) (lf 3473761))) (node (node (lf 90068884478223274941366282) (lf 1117010363385823248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704818709) (lf 900819988549009462) (lf 5704818709) (lf 5704818709)) (node (lf 69826975162423) (lf 1153030365385375752) (lf 69826975162423) (lf 69826975162423)) (lf 6442999824))))) (node (node (node (node (node (lf 548871) (lf 136347495456784) (lf 548871) (lf 548871)) (node (lf 15772016811) (lf 138546787385360) (lf 15772016811) (lf 15772016811)) (node (lf 134704470204565) (lf 9298113876334496874550) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775538391) (lf 6051171644292049518604) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 22541129293829) (lf 94568939651116) (lf 22541129293829) (lf 22541129293829)) (node (lf 99517749035156) (lf 1144030862041055262) (lf 99517749035156) (lf 99517749035156)) (node (lf 8523603999) (lf 1130494775062216712) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544365527102) (lf 747678905762365460) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5704425491) (lf 1117002666804314179) (lf 5704425491) (lf 5704425491)) (node (lf 8523341855) (lf 1134999473396383784) (lf 8523341855) (lf 8523341855)) (node (lf 16040911047) (lf 882795697320525860) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 1153049058962374692) (lf 3326245) (lf 3326245))) (node (node (lf 95119098552453) (lf 900812289282998288) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595147913) (lf 819750797209681966) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911023) (lf 140754334285892) (lf 16040911023) (lf 16040911023)) (node (lf 3195235) (lf 9002902928456405270596) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1597587) (lf 116553870237726) (lf 1597587) (lf 1597587)) (node (lf 129753983303820) (lf 1134999473395925022) (lf 129753983303820) (lf 129753983303820)) (node (lf 1108007568553951430) (lf 9298113886230101524552) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372063017957968363702) (lf 114358605185036) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 13624254603) (lf 963877534318641198) (lf 13624254603) (lf 13624254603)) (node (lf 100617327796375) (lf 6641602578033813061672) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876163) (lf 747682759690207244) (lf 1876163) (lf 1876163)) (node (lf 141304291885304) (lf 91269531746326) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 30238650327047) (lf 117660831187030) (lf 30238650327047) (lf 30238650327047)) (node (lf 1728707) (lf 7822230229749414133804) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 1130534359494672422) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375413) (lf 140748628885542) (lf 3375413) (lf 3375413))) (node (node (lf 88859811084653856798556166) (lf 1116987273641295888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315529741) (lf 9371909855430677545006) (lf 7315529741) (lf 7315529741)) (node (lf 16443662515) (lf 140754334679156) (lf 16443662515) (lf 16443662515)) (node (lf 3506547) (lf 1153049061915164752) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221568645) (lf 139646432993310) (lf 13221568645) (lf 13221568645)) (node (lf 855780147877691534) (lf 963865983540641822) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12691900407449786155080) (lf 9371909876321398472788) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 141303956300021) (lf 6051207674188580175886) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 11543879818) (lf 98966986031156) (lf 11543879818) (lf 11543879818)) (node (lf 1405189058262908968) (lf 7379508369780556333096) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 7047258149) (lf 10403086356) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 8560036937906308562980) (lf 3178761) (lf 3178761))) (node (node (lf 10067542152) (lf 139648916504672) (lf 10067542152) (lf 10067542152)) (node (lf 12027736550504384708614) (lf 9298059827641410191404) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 16846258284) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 17181474884) (lf 3350935) (lf 3350935))) (node (node (lf 31338833174565) (lf 98963563118608) (lf 31338833174565) (lf 31338833174565)) (node (lf 16040845511) (lf 9371765743541136310324) (lf 16040845511) (lf 16040845511)) (node (lf 136905641320661) (lf 1153011673687425032) (lf 136905641320661) (lf 136905641320661)) (lf 3506557))) (node (node (node (lf 2617434119) (lf 1135014319756378152) (lf 2617434119) (lf 2617434119)) (node (lf 8929043885775664726162) (lf 963870381587218462) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056415) (lf 1135024762163953750) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 17181032462) (lf 2072701) (lf 2072701))) (node (node (lf 44531361898509) (lf 100066497658934) (lf 44531361898509) (lf 44531361898509)) (node (lf 1400987) (lf 900812290893873192) (lf 1400987) (lf 1400987)) (node (lf 1892455) (lf 85222217941014) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 1044925280483213348) (lf 3375389) (lf 3375389))) (node (node (lf 352291) (lf 1144052852273938499) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 1116987273641852972) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135037413930598572) (lf 138004682096696) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3178841) (lf 17181884534) (lf 3178841) (lf 3178841))) (node (node (lf 92919873962120) (lf 1117002666804314128) (lf 92919873962120) (lf 92919873962120)) (node (lf 53331750363153) (lf 1116991671688233012) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298276040563618513076) (lf 882780298319167496) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 98966985670672)))) (node (node (node (node (lf 1138821) (lf 139646432993296) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 139646433361936) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098995421161226388) (lf 9150548930943806783542) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204444672183) (lf 82472767504396) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 79791760605864921497911300) (lf 1135001675037114412) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1499191) (lf 1135024762163740702) (lf 1499191) (lf 1499191)) (node (lf 193520556818512) (lf 882790748243132424) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304358953151) (lf 1153030366190682132) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10182981059645083369476) (lf 963886879429279828) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819292335) (lf 9298275998224501112872) (lf 12819292335) (lf 12819292335)) (node (lf 15503777959) (lf 1130537657895387172) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 11140530214) (lf 3309863) (lf 3309863))) (node (node (lf 99517413499013) (lf 92366493253648) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035209) (lf 900815589428756526) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129856946257) (lf 1130537660177088582) (lf 62129856946257) (lf 62129856946257)) (node (lf 3211625) (lf 8707800059272789360708) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1409359877) (lf 6442999838) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 819749693805658142) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553853078) (lf 9298122893429356281928) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372058511608756486326) (lf 134149814779916) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1155085) (lf 107214061436974) (lf 1155085) (lf 1155085)) (node (lf 135802505322663) (lf 9150359772062875484200) (lf 135802505322663) (lf 135802505322663)) (node (lf 1892547) (lf 85221546852364) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 130851950936086) (lf 3219847) (lf 3219847))) (node (node (lf 84023517546408279781031942) (lf 1135024762163740739) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 125908377215173) (lf 9150395803058917769260) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474212521) (lf 1269816) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424567) (lf 8560226090190170095654) (lf 3424567) (lf 3424567))) (node (node (lf 127005338443943) (lf 819750793317302288) (lf 127005338443943) (lf 127005338443943)) (node (lf 1495254455284219916) (lf 1144009971320225838) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 9224480056519836713138) (lf 78074452492296) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3211639) (lf 1153055658985029712) (lf 3211639) (lf 3211639)))) (node (node (node (lf 11074183301) (lf 810740302842593320) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664227982) (lf 1135002771930857502) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549304248956272712) (lf 1144030862041153620) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 1153058410315284712) (lf 738668407972724750) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 17043571204107) (lf 107214464221236) (lf 17043571204107) (lf 17043571204107)) (node (lf 1007677) (lf 810740299420041256) (lf 1007677) (lf 1007677)) (node (lf 7852564517) (lf 1130511268542185492) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 11006312484) (lf 3326217) (lf 3326217))) (node (node (lf 19059081228) (lf 138546787516483) (lf 19059081228) (lf 19059081228)) (node (lf 127008023060679) (lf 9150539918246993887276) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501035) (lf 16846323828) (lf 8389501035) (lf 8389501035)) (node (lf 3260741) (lf 129756331606096) (lf 3260741) (lf 3260741))) (node (node (lf 57728185999399) (lf 900819985864507408) (lf 57728185999399) (lf 57728185999399)) (node (lf 999913480043151502) (lf 900818889037381684) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 134706483601589) (lf 7674593206973476683784) (lf 134706483601589) (lf 134706483601589)) (lf 3408255))) (node (node (node (lf 10134560903) (lf 878297596391964716) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412501) (lf 1135007169977434142) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728667) (lf 136347495825504) (lf 1728667) (lf 1728667)) (node (lf 1711436586065690684) (lf 9003056021156922195982) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10035389073414974177288) (lf 100063074869302) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4094074925) (lf 9371846801737359360040) (lf 4094074925) (lf 4094074925)) (node (lf 7047274535) (lf 1130531059885998102) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 1107975676205924388) (lf 3490077) (lf 3490077))) (node (node (lf 1400995) (lf 95660598870032) (lf 1400995) (lf 1400995)) (node (lf 7047028805) (lf 9372080991117006307372) (lf 7047028805) (lf 7047028805)) (node (lf 69826572574823) (lf 17180876856) (lf 69826572574823) (lf 69826572574823)) (node (lf 3359067) (lf 140750776483896) (lf 3359067) (lf 3359067))) (node (node (lf 127554691580040) (lf 116554675683344) (lf 127554691580040) (lf 127554691580040)) (node (lf 7718232147) (lf 1135006070466281524) (lf 7718232147) (lf 7718232147)) (node (lf 9298276040562678857908) (lf 140746615619592) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 116559171977232)))) (node (node (node (node (lf 1138823) (lf 94568939094046) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856059404) (lf 783718697226534942) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7986667591) (lf 1116992771199860790) (lf 7986667591) (lf 7986667591)) (node (lf 140204310421719) (lf 738667308461096972) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11342520455) (lf 810743601377476654) (lf 11342520455) (lf 11342520455)) (node (lf 65424767508519) (lf 138546787385374) (lf 65424767508519) (lf 65424767508519)) (node (lf 827427) (lf 1130531058946473992) (lf 827427) (lf 827427)) (node (lf 9445881521099734106302) (lf 90170020102166) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12147925125) (lf 116561319559252) (lf 12147925125) (lf 12147925125)) (node (lf 2097342) (lf 7379481350381815316524) (lf 2097342) (lf 2097342)) (node (lf 62129453998121) (lf 16845684774) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375405) (lf 127554489745446) (lf 3375405) (lf 3375405))) (node (node (lf 8412490009117514285188) (lf 783720896249823248) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044949476249747592) (lf 954858786031042606) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13577312605488510992464) (lf 140751448268880) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3162479) (lf 1153051260133146692) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2483134469) (lf 13087146014) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594852390) (lf 94564442800158) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8120885333) (lf 1117002666804641864) (lf 8120885333) (lf 8120885333)) (node (lf 8121147497) (lf 1098955282677432332) (lf 8121147497) (lf 8121147497))) (node (node (lf 139277) (lf 1116988376039227438) (lf 139277) (lf 139277)) (node (lf 1107989974220161174) (lf 6715398561528040243240) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925283) (lf 85221681070094) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 1153029266813255702) (lf 3293443) (lf 3293443))) (node (node (lf 14429642887) (lf 10939662432) (lf 14429642887) (lf 14429642887)) (node (lf 1026930679425286276) (lf 7896026213243641315372) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1049465172316979368) (lf 16845930564) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3277113) (lf 13288128568) (lf 3277113) (lf 3277113))) (node (node (lf 127005875364007) (lf 95663954444304) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027415695) (lf 9298276001523035996206) (lf 14027415695) (lf 14027415695)) (node (lf 68727597867061) (lf 81372987424776) (lf 68727597867061) (lf 68727597867061)) (lf 3449251))) (node (node (node (lf 1105927) (lf 954870334661230632) (lf 1105927) (lf 1105927)) (node (lf 3691405331) (lf 954862082686615582) (lf 3691405331) (lf 3691405331)) (node (lf 1558312547588390986) (lf 9298276022413756923988) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 140754200461544) (lf 91268994875406) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 25840603766799) (lf 1144013272338382900) (lf 25840603766799) (lf 25840603766799)) (node (lf 11585104751533025017898) (lf 7379517376979811090472) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15638241477) (lf 1130537656821645332) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 127554355527716) (lf 3457297) (lf 3457297))) (node (node (lf 34636696838159) (lf 139651063988336) (lf 34636696838159) (lf 34636696838159)) (node (lf 8486466154191170060422) (lf 963864885774172204) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194605) (lf 2097403) (lf 7584194605) (lf 7584194605)) (node (lf 3211591) (lf 130857722298476) (lf 3211591) (lf 3211591))) (node (node (lf 57727112224777) (lf 100063074762768) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770662473870) (lf 954862083492184116) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 136905641205973) (lf 107761266884616) (lf 136905641205973) (lf 136905641205973)) (lf 3539327))) (node (node (node (lf 11208351879) (lf 900827139401121836) (lf 11208351879) (lf 11208351879)) (node (lf 64324987297813) (lf 1117002666804314142) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353237) (lf 1144050653250650208) (lf 16980353237) (lf 16980353237)) (node (lf 1153060609606975724) (lf 90169885884436) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1204243) (lf 1135007172595253302) (lf 1204243) (lf 1204243)) (node (lf 8389107757) (lf 9298113868637915480104) (lf 8389107757) (lf 8389107757)) (node (lf 7986798663) (lf 1130538756467507222) (lf 7986798663) (lf 7986798663)) (node (lf 3440927) (lf 8781532974780047196196) (lf 3440927) (lf 3440927))) (node (node (lf 24741763391493) (lf 117653515780112) (lf 24741763391493) (lf 24741763391493)) (node (lf 5436416009) (lf 810743596881182766) (lf 5436416009) (lf 5436416009)) (node (lf 69826438291503) (lf 1044942876092203076) (lf 69826438291503) (lf 69826438291503)) (node (lf 3318163) (lf 140751447654456) (lf 3318163) (lf 3318163))) (node (node (lf 7181017131) (lf 1144030862041055248) (lf 7181017131) (lf 7181017131)) (node (lf 14430134419) (lf 7822320307239519846454) (lf 14430134419) (lf 14430134419)) (node (lf 66528440148023) (lf 1153029265873731592) (lf 66528440148023) (lf 66528440148023)) (lf 117660831105040)))) (node (node (node (node (lf 1204363) (lf 98966985670686) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 963862685005709342) (lf 130303739125901) (lf 130303739125901)) (node (lf 65426780905495) (lf 1135007169977909302) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323383) (lf 1153011673955860492) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 13490266249) (lf 900827139535339566) (lf 13490266249) (lf 13490266249)) (node (lf 65424633159703) (lf 139646433361950) (lf 65424633159703) (lf 65424633159703)) (node (lf 106994141370981130044981282) (lf 1130538755527983112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304359002361) (lf 8560027923010472411158) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 954862087049461892) (lf 1135023662652096579) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 680003) (lf 9150368781461153497132) (lf 680003) (lf 680003)) (node (lf 108807751456828358694338600) (lf 1130511269750145062) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359023) (lf 882796790993584166) (lf 3359023) (lf 3359023))) (node (node (lf 30239724216359) (lf 954857684640038928) (lf 30239724216359) (lf 30239724216359)) (node (lf 1925323) (lf 963865984212058158) (lf 1925323) (lf 1925323)) (node (lf 1990771) (lf 1130538761970434152) (lf 1990771) (lf 1990771)) (node (lf 3408241) (lf 1153035867104346182) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630814725) (lf 138549404860446) (lf 4630814725) (lf 4630814725)) (node (lf 96218744414351) (lf 1144008871808172062) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510256201) (lf 9372062992111659581512) (lf 6510256201) (lf 6510256201)) (node (lf 66528306077753) (lf 1153055654421626892) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 368653) (lf 1144009973803499566) (lf 368653) (lf 368653)) (node (lf 66524279136309) (lf 783718701655769128) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876069) (lf 738675560972320788) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 91270471270436) (lf 3449251) (lf 3449251))) (node (node (lf 1237141) (lf 138546787385379) (lf 1237141) (lf 1237141)) (node (lf 12027736550504451858498) (lf 9297978762848117375020) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449976939) (lf 16846028880) (lf 7449976939) (lf 7449976939)) (node (lf 3391803) (lf 16375513144) (lf 3391803) (lf 3391803))) (node (node (lf 8486285992611741450374) (lf 1144009971319816208) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040730767) (lf 7822239241346715402292) (lf 16040730767) (lf 16040730767)) (node (lf 112434676557187077582389332) (lf 7305586267904576503816) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3391869))) (node (node (node (lf 4764803079) (lf 92369916395560) (lf 4764803079) (lf 4764803079)) (node (lf 16308936883) (lf 1116991671687872542) (lf 16308936883) (lf 16308936883)) (node (lf 2056413) (lf 1117010363385905238) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 127552879132686) (lf 2072827) (lf 2072827))) (node (node (lf 11745222795) (lf 954863187500105782) (lf 11745222795) (lf 11745222795)) (node (lf 2056383) (lf 9297978760649094119464) (lf 2056383) (lf 2056383)) (node (lf 15906676901) (lf 747682760361295894) (lf 15906676901) (lf 15906676901)) (node (lf 3162391) (lf 135250937036836) (lf 3162391) (lf 3162391))) (node (node (lf 1288081174635470862) (lf 1144050655733727352) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 40136939708425) (lf 94565516967980) (lf 40136939708425) (lf 40136939708425)) (node (lf 138554371817700) (lf 138001997414456) (lf 138554371817700) (lf 138554371817700)) (node (lf 3375437) (lf 135255903092846) (lf 3375437) (lf 3375437))) (node (node (lf 92919941079177) (lf 954873077803057168) (lf 92919941079177) (lf 92919941079177)) (node (lf 7584096337) (lf 9150548929844295155764) (lf 7584096337) (lf 7584096337)) (node (lf 139104664461493) (lf 130851011411976) (lf 139104664461493) (lf 139104664461493)) (lf 94568939094032))) (node (node (node (lf 13356032135) (lf 94564442800163) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025196665124454420) (lf 116554675683358) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8523620447) (lf 1144052852273938544) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 8560027921910960783380) (lf 2089087) (lf 2089087))) (node (node (lf 12013723795) (lf 954873077803057219) (lf 12013723795) (lf 12013723795)) (node (lf 4228309023) (lf 9298122875837170237480) (lf 4228309023) (lf 4228309023)) (node (lf 16577798375) (lf 11007123492) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 8560181053094384680996) (lf 3178789) (lf 3178789))) (node (node (lf 88253503491431971867082756) (lf 138546786844688) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128106595147973) (lf 9371756733043346669614) (lf 128106595147973) (lf 128106595147973)) (node (lf 140203773485231) (lf 1130537660042870852) (lf 140203773485231) (lf 140203773485231)) (node (lf 3490145) (lf 140753863868472) (lf 3490145) (lf 3490145))) (node (node (lf 11745468587) (lf 1135024762163740688) (lf 11745468587) (lf 11745468587)) (node (lf 7852433429) (lf 9150485880549023481910) (lf 7852433429) (lf 7852433429)) (node (lf 69826975031351) (lf 8560226073697495678984) (lf 69826975031351) (lf 69826975031351)) (lf 13087014928))))))
set_option maxRecDepth 524288 in
private def p32465 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5684390df0ea9440602480c2a1ff1eec3a6875ca1fb017c27b50fb891a1a72157c2a9055e0bb287cc7470f6543de3dd8787093d1d4626981c50a6907060b681c08b7f00cc1fd875d0b7e1ae635c8750a1eb0dfc26b90f38a0214da878c50106fe135c29c50ef800604b2876c16500ba422e27c908a812b15042b140938126000404a50eb863200cc19650cda19a157a874c6e90de9439e10382eca0f341e43a647398d9a1ddc39c82c6a1cb00cc3ae50e382ca13ec0d450e18636059427d81a9068a0a3c209862a89ef0c6c27b841706891ec627782950c861ec483b90d6a1bf1ee43638090a1bb1ddc38750db8a0a1a2c84b90d98966162a86bc4c10a3d4346868851ea1ab147c869c34321a341943c650cf8ac2433625985e48ebb0c6426683fb065910be36787470eba0d0a1a0c31b068110b62168463085d432e1f8842aa193169427084bca18f0ff41964fc986423f22862c0330121430e0249090a1830a7c3d8412b86360d1409590bf8dc61d6285ed0a900be1e4c04890bb8eee1b3215dc50b00e60d5a15cc2b905b20aea82fc16320bd1ec60b290b68da31ec436850b982ca07340d3907f012142de277806703511e6e0b280f9052a06a4096870d8e1a1b8e3cd86e2a16b062c08e828ca167196c23f83070d0a42c67e0815ca15f12241a48426a00701fc801500b8626402a2f7c38909ae14ca2f4c16b0096064a2b4c5ef094a17a22b2c56909461592856c6590172413c2ac82170f8a1c6e3d1871aa1570f541e680ab01c542a6276851ea14f13940cd50a18b4a179a7d1c30f05653dce7b98fa32141429625090a38946162a850cf731ee139be32186411cdd3e8e3208fa29c7b190c3208e3c83031ee43aa8342806f058c01b820f03013dce321863d1ee5427e2d290968c5b029407140c5814a0312314c629095a18b23dac2d70f6a1ef284ec16d038714340e1509b8616403a3ebc7d70e8b0b5c3a48744a1331f44397c7b70e5d425e282868b0c4d425611282290402030a849c6270c4a0ac421446938d260c2c2c55091814a030a822c14b01851ea63dd87a8a087410c822508f82de0804014508d8d16162a83ac05f20e9422e14b81a8a113006c25e508789f60d0e18d8342a10b0c6c03583448e071c0c3d5c79b0f55420e12d82eca10305b428484bca0ff1e14363507d80da416283dd07b139616d44e1507b8b6e16e44fa47018e0241e63dd86c8a0ef1e143c6507586360d0c839c08f20e31d543dc86c6a0df07fc123506d9ad209c466b506b8b12038c1e745a9897a198c2d48474a0d313f429a47b58f9a1cf235fc6bf0f69419e18d833ea0cb1ee43aa5063852e2b5a830c163030119ae32c866a8cd31964334505f84e2131c01d8182a0bb13141b7851ea0b705940338295034e1c2616287090f721cca82cc1ff0152038a065c5e10cf1031e063800f0195415e1f080f0a0ab198424586210d31414e18686610c0a1a8c34c50518bba172c25e504f85ee1564337504d861a1a6a825c3ff02a11abe1cf8665091a15f434d82db0a9519ee32f86790cf6169426d84bc8d5b002c35786aca093123c34390479f7e1de2811c0070002408a813c425204d411679d863b1ea9410e32186371e814106189869ca07f13640f08536a07b131c0c04405856e10ac12d83f1023d100e201840508e940ee362815aa04f0ac48135039815208fc07144958c06125428f503789aa14d2812c0070002409281ac26305d940ce19183830a020d5a7d2c25b05693dd67d28f710c6e3dd27d2c6430c763e923b5d0290e691ad635a876b08991a76330869c8e6f1e6c39b433b86420cea818c32102d6014c014502f85060bb2199c4d706653fd626e833a8f5b00140008ff48db71eec36d47978f721e5a35cc6b90f5940b6814878ea057139402983369feb043c7fa844ca0531eec38050278b4a18aa383c0fb05d91af635e8706815b052c0565025898a147c7f7832ca04711347fb832c9ffb1e6c3b546f39ffa1bca810c1870051406e1dd901aa027404c379501f8ad60932362c6f30d8a40763bc848ea0370ee412650198cc2070c284850d0d39405e28681c0a02b05b40e150138f9a1de208cc113023200a2808cd3d077634e2807c1ff049940367ff848ea017198424685890d3540260b6850f03851b763cd86dc9feb3fd436d50078cbe19ea802c7bb0e99400e28781c0a0031ba43bd47198f821c627ffc7bf0ef53ff63e687bc9ff71d443bb87049ff311347fbc74d1feb1eec3b44ff38e521edc3754ff18a62195234bc6610d2d3fbe3a687bb0f1d3fb63e585989fd71ca43db87c29fd307fc124453d8312089229dc53b094214f27f3c22305da05cc129827a9fcb1b0c3e34fe3815e3f862a68fda9fbf141431347cb8f961f343ce47a19f9e15543e285990d831b043d04fcf85ea3f3a7ecc2f11fb13f760b7817105d93f6e0ff82268cdb19643364fd98cb216dc3364fd78d821b5c07846e98f821ba27eac18504453f4e192832708e93f167e2859c9fa3155410b4fcf8aaa19ba7e6c25b1f9707fc1764fc989c20ce23c2c7b90e111aae3558785093d1c8e3d187228e3f1f3438f4fc787e210327e2c79f0f7f1f043df4fc38f9a1bca7e0c7d50df71e0437d4fbf8f9a1f2a361c6c30ddd3ef605a81531f7703c47dcc6e90f821b527dbc0bf016e269a7dac39f0799) (ReplayFast.packedGroup 6 0x43f483b47b79daa457c3db89ce9c0f078c85b4d0d89fe192489649cf9a1a3b523dbc2bb008201cc8b346d1a17a3b3a358c6d10d610aee8b48ed50576381c1d28e5085770aec76a916922be050c8b187b7139e10644f083e31855273e77983a51c350aee76a814322d20aec0a28fd121c2102c4e780e71c29273e8af87b7139e2fe620c89e0939f05147798e7d07fa277a3dbce0d074a3a6a15dced522d2457c0a180730576413c0a282b90f6e01845fc89cf01ce386470b8e1d22e6384a5fccf051d8e0a7c5fc49cf939e3b8c73c8eef1d820c64262829f222d273e4e78ec31cea3b2c18c84c50532445e20d9116939f0a544e747b79d3e3a6474d8ea51d2a131403187b6a2e713143db515fa15a01cc81e915ea2e31bf422b4bf988362fe28b7c1e30a6d45a68b48047028a3f448708523866e0cd4270840c8a43148c2488520a2db10641a087590dc6441c73b516b839e0a5420c870c9f93101c7e44a65943629941608a76a2d301cc023916786ae128419b50fda1fa3bbc31b8ee6a2cb30b40948bfea2c701cc81e5161828a1032686c3611da5342e6858d0d08e9457e1ba83691de93c068aa8f00a2af3f0c0ae514f898a14728a3d08721ba438a89ec6570b4a1952891c4dd066d43f631d86431e094386231846b079d4326147862ea17b3b5c0e78ebea17314240df50ad86d20d847794fd188b23f42849c6dd0015413e2878356a07b14041ab50198c8641da7e8c45d079d3f3e03590e08e7b0c8439e4fbd8a1a424a095c069025516fe1b885be8f9b017485c47c186ce42f23d0c6590f411ee617a8fbc8f6f13bc8a747b18a0a451a372c05d0dc91e9e03591228f47073c3d8478b85ee42b23c4c16d20311e0617b8fd08eff0d8c89e44f9852e13e224bc067092d1dde19090c88eeb058c81e47738cb2413a065c65f019505fe0b1817e8307058c0c141a582ca06921a2c31b0689069e0b281a68d07196c34146898cb61a22342c65b0d091a0632d86808ee319647e7434786360d1a337c6590cdd1a1e32d86868e930dbc8ab46fd8e921bf2378c7490de11b663a486d88e831e043a047658f021dfa3a3c7810ec907f63a381fc8d771d1c35d473b8e8e1cea367c7470d9d1ade3bb86b68eb71ddc3ad47638f461d8a36bc7a30dad1ca63db87288e271edc389473f8f821cfa359c7c10d651d863e087608e871f343a1472b8f9a1caa354c7b90d51168e3d385a2893f1e2c24f476f8f12127a22bc77508ad1d0e3b784568e831dcc22b473f8ee2115a16bc74305ad1c563a082d68d671cfc16b41fd8e2a07f2005c6b300151ac6358800a8d531aa400546b78d6e002a35dc6bb0015433e33884db219d438e03590e285770c8c15d50a786ca43f2265c16b214d00de2658036a10f01ac843505f83aa417a826c66120993fd61908ff486670c84199503f8a0640fa81cc077207104060a481008b5f198c2d7420982de082234ac6610d291a6633086988d37198434d41bf82da06fa0dec16d0379066e0b5819a833305ac0cc419582d606520cbc16b032d06ee0b681ba866b0c8419a454b8cca152a33cc65f0cf119de32f867686af0c8c1ab426782e2099a0c9c16b032519f632f867ca2bb0be4336433786420cda80bc07b202d410624690408f5f142c3d7505586224152804c07f201140ae190902aa2a33b1477984ef20ed434617082db05690cfe276831b21a20cfa83bc36f22a106a6277816520ee06a236dc6db021d456e22e83d2a16f01c4050470d80ce0594883870d216d431e1b790c6a2b30c64262836f222d455e01e90c6a2ab13748884fcd861e3f32377c6ef05ae1e043a147118e8e1c42889c1cf2225450e2829142a2a7150425e5151807a41747f790c6a29f073c31c908b20ef41dc28f501782da0ac480b514d8d5a1d5a8a5c46b0861449e893812ca18f0c6426290c6a2330c6c88c46cd8eee02dc3668092a293007c08f5147a1b2189224ac4eb09290cb618c832ca28b05940d4511382ca13bc88951438d1618928a0c0e5011d070e03d816d0562070a89fc4ed068512563ca87b3092944f6261863d215144ee0178090a273037c0145137814e11d289ac4ed21a543e62a18474a093136c2a086710abd41062c490408f7741e404843c9879211d23d7c32300fa10941ab479b80ce1e6a3c3c13905711cf6028833689f3073402e84f90c6a43e2278c47f2091002627880088e130c2415b43d58642135c023833687a30f4423283d48803133420085c08dcb073414b87092115180e3e6873d05ad002629f86030f5e1ecc3dd87470f0e1b9424f8009025944ce29684bca26303e4897c3fd007a043a896c5a50c49448e20c9122a257134c04a4755805e1d52891c31b039a13ec891829521c5400e0b69002a1f3422c2d0860321f21c42208c6150571103e207845b0821442e035910aa25303e41fe812d089a449e37287470ed9449630a842c86730c8419c5123a1ba0d12890c4ff0a69447e2358465084d447612d8286a2370b84123511988320d1288bc03d07fa03e4196812d0e961b7e3dc86dea22b012408f4497892e1244889c29503514446190804d066d443e1158578a21b140c29a510b89ee4374845c16521151d363a683fd0f761da4228510989ae14d2883c0f90259441625784b10051437686e875aa2070c8c269804d06fe0cda86fc48908e9)) (q (ReplayFast.packedGroup 6 0x46262ff8684a30f0c048c2c5f50d09460e12a860282ab0bbc05f810d02a9460628181bca2ff0ebc3b186ec8e8f1d1c3e3517d89c606528bdc2230406157a8bcc051224541c6259855e8327013c0c95057824217c415b4ea98356091a6e6c4d9032936fe05c80d702be415c36b86f89b773aa46df806b00d236ea6dfcea91b9a019c6df4ea980b6017402f8ea89ff301741b284fb012241c41a2403d87fa00f47fc832ca2ef13648bac045032d458e1c39162a2e74354139876aa2cf13548b34ffb807e43547fd875c81fb03f4014516da10617aa07dc0fb04cd146e03b851aa2d71c8411d51698e461c528b3c4fd0c9a14d2863c7bb0eb941e6017913b20f2431a817c00f015240bc0cc42bb80ee0aea8afc4ef0c86417239ec4d70e793b9601783711dc945660258196a2271394889515185da45362d38266a28f06fc7e681c0a28b42ec0455143809e138c1428198866b013419a514189ca014c19d5131805a41d22a4c549041144a601680592281446605b8092a22f0df4815511380a60ce281ec37d222106060c086fe9f9301447e44ec783c23b1a1e4c4d720790f0e1e183c8a1ab09cc86a50fd89aa1934299507f89ea00b4072907ea1ab133c0c150bf89e600b40759074a17b046c14550b984b60ada3b5c76b058942de27a805d01d241fe119808f20fe069a81ec37f066d40b628781be9fdf13cc02f802d01d63f1e1a18f05a0e20232780c03d04e2060a77fc067052a451277dc4e303313be601f835d030640b48544ef784b60c3c15b4ef588b210aa777c11b1f8d3bae09981009dd313640cb4ee787e2437a35ec03f09a23b9413887530d7a060a772c3fd06590b263b582c89d9713f42994ec78a0613640e081bf03323f340cb4ec589ca0662760c4e5032d3a9603284190d6b1ad43ac4ea381f2028c01a8ea1863645340324e9f807a0c6407c909322613a7624484269d37011c1c680a09d0701740e8913a93fb27f4502843313e5146e122850920290aee12290b883533a54833406580d24462031ce4d00c6146c0f180710a06070414782bb06b205140a181a900ca45b474b4e8186120c5a28dc51b00ca3b5419e82bb06b20e440238ed70cfe13b41a1875920ca3ff43c68e831db2137419d83f90286113420c8e969cfb164476d4e738a1a06fa28dced300c639f4801850f051e0aec1c0851b1dad1ede10384bc8a37018c0388145037e08ac76a851b1ce6190c31e85890f6d146e0a282bb06b23b540a1851a9c9f118c23583d28a373b447678e971cee1314030874922b21d3c802841b0d621b743c78ee1226209d476e8e4f1c82146c2748eda9ce7190c31e8eeb1dc639e43db84e90b223a743a44e5588d211cc1e74e47880e0cea70dc4ed098a43524f6c4ab0abd1ede31890fd225a3bb233fc6431d9d15ee7f7851a80c7018c726412b8bb61022031cebf05760d640a1857b1daa3a5c73e814500c60e341c390871da21d5c3ac90051ffa106473b812b0cfe3a6a2bdc2bb1daa050c0a2806303530e1c769406386b21b440318e970f6e3afa031cebf0da2018c2bd8ed680c7018c1ac8ed3070206a47238ed6939f13f426985348cff18c476a867f0746273c22483d107fa41a42698e80939f106470d8e7309fe395429a467f887611044f68fd121c2102a095c4fb0636018c0b280f9007a1ab4067812a8af743f403186310c8618f42778ee51cf23bb477883810a1616947208ee3139e189477587490a2a19fc119857a9d3b19fc2bdc74b0f2e15ea74dc3fd089939d61fe8e749d33135427f86490a693a567fe87589cff13dc20b8e7e9d0713042c9851a9cff1d647fe844e9cf7019c88947a38e861b9a3a6c74d0e9106a60d48ef51e0a3a7c3d18e7f053e44a20d4c4ef1cf6131483b81a91ce60a7c7414e7b9d363bec73d829f08361c32723c4ef1c8e1e343c2814509de273c8898e9b20ee39ca73ec09f0575394e7208eda9c9f164476d8edf1dba39047704e4b824a1ab2723c51f0a42130c26285911df23bdc77e8e418b4a191c8a149cf9dce13bc7718e79139e1d2483b850b0e9618c431e87851dda45142d2828f0c55384e261863f0a3d1ede70c8ece8f47106c78246b188363b7a06ec6b101b90aee70987b7057601040a187a31cfa391c729841900d205147208e071c9e392c14a84fb220e42fc1a24e7d8f46384c3db82bb0082050c0a28e071da63a5c032841906821d643718ecf1d7e39dc14a91069cab135c26a8e9b1d46394601e875c8f47384c3db82bb0082050c76a87a300e239447238e551ca613b420c8069068a1d648328ffd0f1a39f405089e11c9e07141f586430a4139f622786431c9d39463d180711c261edc15d804102863b5405081c51da63a5c032841913c20d043ac90651dae3b3c7fe878d0c8614841f5844e9c37105c75247a39c261edc15d8143028a1e8c7238e411c9e3954725916b1ca51e8e76a87a31d323b9473c8ee71d82421c20c8757200a1d2477191551856164c77447a39c3601843d18ec51d8e1064321834113c21d647fe844f07d630aa3d1c061052a1e8c0e78eff1cfe421c20c87590dc6441a3d1c295228e3bfc73e86430f463c048a84e1b9d3a39cc74f8e950c86073c277908720ee419474d878d22aa435c7504e19852a451a709c073209e40f415d804103d20282706c0a70185273e7718e791dce) (ReplayFast.packedGroup 6 0xb9c647816b02da088c67f81e903aa02fc4254c8f807235046978037191e3c143218149029600a419083231a6a34e426281450286331c671841900793c160238045008634d467f8cc703aa1af2647c36f191e0d641b78ee5a24634d2647c0471a691f362a0869a83d713ac31b851e80ab014c0288cff20be331a01ccca90292052c02a81eb00520c8469a8c8f1952052c0a4805503d600a425a8095006e134c17380390f991b3602f806b83a6024201cc3231a720c8469a835b007212e4035838f1912017c77286310d9a19343258d4d1aa20fec35a4ee580be14d40e281e11a5e34542cf910b0d8e35443c290651f9d1b3616e83168b3f0734048406b86b614dc299903f038a079468a8c8900d616fc04841eb806e05ac1738223096e134c2b140958292052c8824055806e32a417382dd002a004c01580951a6a01540e286cd19120dc483a859f09fa140c28084ff1a2a092469c8d5100ba07ac78290a68b3f322469a837109a60b7429b85350706167c69c854100be352427983430eae401418b90e50c9a35322dfc3710d921b1c802906521ca429c6a686491aa1167e25e855f0c62167c33385c51a9a13342df46cd806e025402a81c51a6a010c6638ca908c211bc1fe840b191e134c234846f071e14dc28084ff1a723544213835b082e308a02ac03709a60b9c02a85410d9a322402287cd8446158a366c05509fa00dc2698013002a150425e80951a6a32a41b88fef077234e488c84f780be0dc436486c7200a419487284f71a9a16946a84055812a34d46548c8f012a34d48a28c8906e200dc65482e700aa013c11191190d9240148728d4d0aca19c46aa4055812a34d48a28c8906e235240158ca905ce0b74230846f198e015420583fd22321b248028ee5092245bc0f08d2f1a2a09243e686cd046634e41dd8cb2a2df02dc4c45145812a34d401b84d319520b9c230846f008a010c1118cc708160ff483a838f228a140c8b751459a920b9c16e8d150492491c6598233163202d44d95075812a3fbe69a8ca9191f0e9469e46cd83d641d204ac03719520b9c0298047044633fc6449249012907ae0a580e501c632ca04ac047191200ac04a81eb0a06140427f8d151a72354420b8ff8812b011c64484d306b20e241bf8d3d1a723fbc04a8d4883d7011c644805100a633fc230846f03d617bc19985650ba610320f5c02b1a7a03ac1bb80930d9240a46aa90fd1a9a4354697403783d6351465491451a6a011c644805319fe00ac17382dd006e0d941bb837b1a7234f46a083bb0a02406c659805901ca323c0e281c9037e345201bc0471912014c67f92490d9a00da924c1d31a5d451665483a91a89341e1ac8092991f00dc8a287048d9b1b343824c83991e014c0238c82991f323c0228d06a48f052c07152458a0606fa0f5c2e7044e3514654924519fe083c0a4814b074e0ea469e8d35064200a40b684a91a2a0cdc1c58389191207ac0e4884aa48b32a46a28149029640c41d48d34a0eb0d7c83a40cb88ee032a35ac4170d6a13da921c0bf02a549060d581eea47f046c0a3523d887e11044f3523b93e248e62208a0aa46f0c9c1918428a46b137426d84088a8f19942a38474a46705bc0b68246823b04742ed840ea46311fc32d873ea45f0fc42054285850a4872916c205049948ae2e685df097948a625684a10bd546161809184a44f0db4912d001091d1e0e36c8782843311ac232842a842b08641668214a4473efc7e1830723fa057c2b580cd07ad452e244914b07ad48861f88489069242bc21490b38be20484859436d85ea02d40a9436b86da0dac701521f9f2637dc1bc8f949eaf15cc7ab521d89c6066a90dc5890495093e306848b0d31092e12782db049548662449217826610aa90ac60d2081484e0d582b8a42317c415a51ff8c4247fa907d0d1049148362b5819d06160922905c50d03791e2e0fa878aa4130fdc080520780ee06ea902c1f50aae02fc10b52038f5e413c15a52018ae647f28ffc139056d47f618384870d0d47ee245904ca3f30e8405651ad820646b286cc4ad21b147de32d85f504aa1f5c34251f58b5603ea80fc0cd203d47c68f8823aa3e71234826419589be06528f8c6fb0e493fae7f5827aa3df15cc34151ed84aa0afc13d518588fe46128f5c1f5042d47a62ac866aa32f16f48cb51e7835a00a28f2c5d50cf1478e0da8fa2a38b120c8e251e18b6245728efc4db0abd47761f18598a34b1f248c647b185660ad409c87b09fdb0bcc2de866c8f3f3fb42cc8453234a1e7a8edc185050d47662b98686a3af06140f351d584b60a2a8e9c5151e7547462f881210571461e24391868e8f1d1c1d55099a1321a128e7c11b081947360ce82a0a32f0bcc8cb866c8def1cbc37b51cb837a40242c183d0a39314240de43f387e604028e3c1c91e2d47162f98684a387089c8e0c22309be06628dfc5150b3946f67e28668a37706148db91b98ce208928dbc185051146d6360859aa3670fc421451b18bea09540cf868521320a828d7c353097946b62d8828aa357067c15051a985823cea8d3c07700513fb67f68686a34b1d841d751a384aa067c38a91a18e4608da8cfc3070d0a46767e0815ea33702bc8ccc54d044d07f60fe849ea32f3fac13e519585c208928c9c2db044946462da866ca31f114c1d7518d8b6a45728c5c30b0499))) (q (q (ReplayFast.packedGroup 6 0x23c1df81ad048d024e23482dd05c611bc302869921fa16ba047c47308d2069c2c5402b811e34f46a284f5012634e40b2802b0ea2060401b8d77195200b485f8f051a92354427e8d5508e611a45df81a781c20f3a0c0c4f52089023e6a284f5012634e40b2802b09a61d440c08d35208a00cc69c805f08d211bc01b8d77011e3c1436385bf09ee35443c2906509fe3f3c29a8d15036201ec214862a83030e24891416586b20d7c772409389ea3514049837706e234f46418d348127308c03c8cb3064613d4928807d19c6345402e81650ea206046bb8ca9012600b405186c906aa0d344f089730fd6392a0c0cc2305ba0c8c27a925105ce01e4123801b1a2a017401585011a8a134c3a884690302440c0488d350d921b1c80287850eba069c6a68d490a82162c25e834d0b4a43f434c4c23864613d49288d1500ba00ac3a88d450292052c01b80290302440c0b58d3519fe13441b880910d9240a4611906089eb003401b804d1a6a0dc400680370092331c0258cff009a34d43a886bd1a5d0de62688f00805735141bc802b06b2455427a402b80563502217c16b009600a2015c379005610bc6528d451a6a34f426e903c994b32941bc87511a2a0174822804920f2331a652c02b06f210bc65283b91a79329619192510096020c17382dd194a09340f8902c994b0cf4808442f86f200ac6528ca7009a01243a88d35198e10bc659805920f110be3a883cb1a9213a42c8914f0f1e40a421780c6994f41141bc4ca586f206046a24775a1a6384a217c7511a8a082c110877519fd06060a5842e80570de469c805f208a00ac2768751009633fc063820b03021dd2611c20b019110be015803119fe0884064437986f234e401b80571aee1d446a0836709da44c42768367085e493c6574bbf8a8242321bcc379006e01fc5df8079001a1d446a283b91906308c68a4c8386fa448a611cd49194a00dc02b8d77034e1c3c85d808f09eb35041b98d34834f13d40d3823319652efe01b807900fe015c3a883790772445c6a48d351a2a32cc6a08ca906e641fa1bcc2dd006e01e4173807f048e01f43a88d451a2a32cc6a08ca919c634f40168379216e44a46a486c70a82141c3c290c11aa2162c3458d5491c3403433747519a8a1d444708c888ea31d444e9cd4103b234ba3a8c1c508c2134c3a88bbf0a82273c325864913a52efe6a488e1038a2efc4878c89006e2fdc03f8d3918460d6481f4c2389e623840e28bbf121e3224654802d006e015c6bb8fc68ea31d4447081c5177e243c644803700f62fda3a8c75111c232242818bf68ea307142698bbf121e00dc0068199003a2384644816b05ce0b74171846f056e1d445fb8077037a09342a084bd0b9216ba5fbcd15039a34ba487c04b121d2efe4708c89249233fa533c4ab0ac5274e33c855e8d730e0c1e944018d721002487c4df0442065a470c143028a497c5df81c508d211bc5fb89d3071a0e1c21488e11a72338c23784610816052c0a4807102da00a420c8913198e0ff469a48e188d211bc21482dd05c60acc671890f052a34e420c80990292052c47088e30051243e2378461081605240a58cc31a42243c68e49d3838a2efc5fb8e07014201b40398d1519c611a4237842905c60b7415982e7052a091c69c8cb30832299c4e94bf79846381c5fb8d189847332c673814908d21184237814b071a0e1c2058d5908523574487c3fd0832244c487809900512fde673806702ca332c234846f014201b40398cb70852357420c84fb17ee454c8aa8d61195e0d847514bf799961184237840b1ab20ff41ad8c22977f07140238bf7177e339c6658d591a32019c1fe809d24b6467c29d8d5d09fe18c41ad86b51ad52fde2698503013a14da5dfc46f08c2011c205804105c601141438083038a11cc23482dd05662efc66d8cbf19f6320c1fe8295013a496c5fb835b1a152efe23784610816058c0e38cdf19863474653827107fa2efc4e18a57024e02c474f525fa4be49860068041006d497e6a0925f1a2a073c697525f80e249768228036a4b7134c879516f8292052c8b752598292052c25a84b70051495e31d86b4a4ab0b9c0a580c3018e012c112525380820282928c149029605b403f8028a49f076404950758292052c83a524d86b20232925c48702bd491e26081d10a39424e17c866e99eb04a42ff8cf4a05b01fc816410fa126043a8cfc4d30a6d1e9e1b287a69ff310647fc4d8989f61e6a6bbc03705ce11a416e846f195235dc65980e5191201bc038807319c6091c69c84290832299e68a8ce305ba0b8c69782b3052a299c06b8b829aef01b403c807700ea322469c8d1519c60d943d38d2e9ae335c41b78d889ae335c41b18d769b130d6c6c4516f894e12a4014515389ba011c1c58336a28b04e488cc615056d441634f8678a0eb05ac0228028a0e7078429a5031890e467a7f7c139028d3296018802d19490a1602782849e0b017c83990a68fef1fdc21987f290af0fec42b4c8f817e265a02ac05f068900e62a09080806f00dc65480391a8234bc3218c8f191200b40ec837b22321b2485d900520521e4c02a8321064634d469c84ed20b9015632180551a6a13143ae915f20ba07ac6a68d1509ce13a46a884db0b4a05b48a98d4880ab05240a5903100aa33fc01484c702da147c2778d14991f00e46a08d2f1952) (ReplayFast.packedGroup 6 0x4384214533584a60a1a999d20b201206ec03d842ca63f096c9658fcd0cc64c7a381c7030b814bc69788c18a663188434e52ef960a4bbc56d51f18ae647c2997cbab235a2a52996c5f11ab14cae0ef8146a6533cfc1fd8f34a64f15cc8e48f3ca64b1a0c31c859aa64738c40728e66a64343a48d651ef8bea47ba117c22f0d054c7e12d8fcd061e199483c531d891235c298dc5db25094c662ed931782360a3294bd2970421320e95c8c8305194c568958656a62716142bf925aa62301dc72c47cd851a0a2c26f82d90f9a158a930c34b0725491e5aa8485248d081e1039260a61f493c2144caf87c632ba986c0d71ccd4c2e1a48392a6133f0c06b829b08aa057a983c6f525294c168748ca4a6070f8c3dc52afa55e2af2980cfd30cf54bfe0c58286a09f155c82752fd83160a3297dc5f1208130065ca819f18014be61f180b71f754bde338828ca5eb198432f8c78a5e7045c14352f1960e067c5d652efa30e2882976d02b081d4bae5c780d714e54ba655e80d714414b9e9718a36a5cb422463952e3a1122a4a970c5310cad4b7e8448c14a5bb050c92052c9a5922ce296dd00308590d4609b83510859348616c82e11a414b668588d58a0af356482b815ca5af1bd40ac52d5842205cc146525d82e24972969d0d316054b4656d8d351441407e8fe901f249532fe0578cbea59f49dc5d452cd8cca080c17652cb83221764144429b9f861c7c14d8602a5932d848c38a36a35b121c8d652c781ae2a62962c06d01414b0e3079270a58315540fa8212a57f1c8c11e527ba4f62ea295ec14505194aee1768287031e423a95cc1910bb20a327ebcfd70df14ade1b68a36a56b0db458e52b386da2ce2958c18503d14abe510929515f108be16a822f05414ab6181815ea273038489c52ab829209747e552a9850e4a9e2d892a582064a8e17c92a1a522054294fc7250df6056294ec18f022e0a3294dcf311d7a0a547bb52999cb2481c787529782e60a1a94ac0d70606448a8e5d20723954a4e65292919fca4572947c71b0dd94a366aa86f4a51701ec0df52898bca0a2a943c2e104914a161468e4b081d4a0e0158d772503153492a527f8a82089293ec2e10502088a93dc0d7152549e61b68b5ea4ef422458e527584b63552939c1f305d949c62468698a4df31bc8448b60a48f2ce45aa9247146d49b617082e70f6d49ae1708288a4d30634933c09f03e14996103839f0aca152a931c13f0515394612f85ae88031004728493985120a2c0278196926f24dc49c84bca4c30e7c2a5525fa1a62a4a92ec25d0051496e7e58fdd04be12f214dc23505360562894c2f70ab219bc3e386c32485187e30f9128a4a30bb40f98216a49f11ac1e65249849247fc12652478252057290cc3130cc2187c30c87b79fba1edc1764ee980963ba28ffc077038147a605b8e20a3b341643168fd4a01f0c4c80751cf84be0bb28d6c0d702bd469e5d580d71529463e25284a10c5546261768fdd040612f23c4c07b0f1145de026833aa2bf02bc07a515780e206ea8aac0e71c61453e16a8236a263161425e51298c3212f2891c48502bd445e3748ca4a20704a4242815c9f8b154c1f18fc521a543963df90d38aa619ba866c54d0cde43063e386c3194942fe374836ca16f0db437887c90ee542263b88fe506d941fe1b68b64a0f312f430981b70569418608181508c27182430984bca09f02e410b503d830a07c2817c48907a540461a4842c9b7f052c8174bf9860636fa278c65b09e10d761ae8bf88af70dec2bd500d89de491a2cfc05d0b3d1b361b286cc9df3134477c474d86de1d3270dc35d1c353f3e18291d89f8f0c448ff4f0587ee4862780c1cf22bd3a0e1bd8e828cbb012470645a38cba168a772c2f5248535662438d589a730c0469c4ec185f2054a305c48d0c15278603989e0977f14145df4ea986e24392751c2f723d1066e26f819a913f138444f4e4b80a63b02723c1e522ed0f561c683d49ae301fc82744cb80a6132a6b5c3071f863efc2438d5902ba17c4090842a9ac30f7c2474d5da05645541114d59860e1a126aac2f90dd21efc0a891ad22b935362d8864722ba0adc3de812122ad351608d85e1051534f60d58fa29a73120c8c44d35890e3f0c7df815d05321a12690c25d19bd043e0518035021d3476240865b091e13c43bc856b1f86426c066815e9a33411c3424cff861e3aa267dc5db239d339e2ea867699c70b840c2822499bf092412680a5234d336e8ca8288999706148ca91b68c17160c3058694998f0f8c0784cc385f232fe0a986f10f9219ba65bc0b7195f03c436986d51f861d848c7815e995301dc84e4ca78afa12f2362c6c502bd329605b81529907172425e419b809608840cd4c2389b600e25fcc033098a13b404887c10d921b1c8029065065a10dc02a457b898a439431e857a93c30e14929489f80a2391a3f5c28f052a0a6472b8e650a1a07022dfc38707a910be0a4814b085d13de26d90cc8303227c2c4890c811f174c33c402b80563224930925d01323514234846f09ee00dc6bb807300de10a40478d411a72338c5fc8d7122a60dd469e408f89ee00dc0398d45011e01cc0c044f7a4c2411227ac1430855069e01f84d120c10606239846900da0f5a0b2c07701c5024e00e9088811f006c00e84d305ce0b742a084fd097a14dc29980930b16)) (q (ReplayFast.packedGroup 6 0x395c0ec81d300ea3c5c75f8ea703220a648908f1a9d3f1efc8ae440188022b6c53480d717f6396c74dce571b5e073472c4e5ba0b218b41134bfb85f20c0c06b854d0cde1ef43e38fc30d8605640a8882b82424d4a3f5c6a326c1100618b8269010a4dec200819f1cae18b48f44401a6f62c142008e590c5a02dc711440185f2288417e84010fd6056437a87bf0c8219b2200c2f920b24332042c6310d464d749b38dc91e1e021404481d91e2e192c3268f1b1e320a6473f85a11d4e3c4c09f90f51d0a100478846db8ae2020c18b82690286051474d805700da01cc04c86db171e2e1455e882b17560b0428c853b1e7520ae5c286a317524d9428b842d0c963cec78b82951d591b6e415937b1cb2392472b8e431cb60a5407c8419182e2fec096936908861b8401a86da9d3705140a1831726f215c45248b8527022af445482692706034c06793870d462ea45d5851505823cec7448eab1d363a7c79a5387970a15c452482f926ca2ebc9c38bab270a461a9c3cabd25722ea49c3842d06920d4c5c785370a2e3d5478b82971e754e1e2f88d59270b445c3e753839cb21fac724538185f241f4866c62d219a089a9becbbf08594de60a281430ae20c5c9bc937ca6ff17d4818537d84d220ac9bd8e591c92395c3f58adb182e071c0e7863b1c9a397c732819122414dee97480d7234e29a4653c19f05823c3a415c6a326ba4d849b382fd1e1e395c7538e8501aa035c93d829901f220bc54c882b0ae63c6c34186470f9e3c643748ca71d814de60418571019a02dc9b4534f86924c3e24483cc9f6712249874cbb8a6a064426a82889943328465d4cb184b64d3a650cca101ca32c2738c50d00ee06fa6d8cdb11cd3452c9b24db19b624d8493d80d71532452c2b98a890bfe3eca6d8cdb11ce207647345377860e121c9a646978a6a41a427f8696a6eb040c143537389fe189a600c103023630048d2c2f902a21bc48d2537180da028400780e2a6df0fa4289859aa6db4d845c2536b8ad647ca9b4cec11f7203b2653c3ff021d182e246860b194e1a6a9b3c19f26c14d965c28b9f175e29249b1c485060e34e409490b0a6c330545348c1b26bf0c0c99f535d957a2c0c56d8a2116120bf499f535b860a47129acc4a50a694b4e17c8ca51fca4b4a9abc39b075d4d560df850d02860ada9a9c103028d4d467938dd303a63b329a7d2cb0c254d363428d550f9d4d1e2b5869aa683141486c8626a63f010411153138be21a2295fc1910a691c9606b91ad0ae64afc37c4571928a25042b8825b06120c5c989872525ea1984175931f0d4d4bd69418fcc8e4b0c2418b8a97175a0c0c9a08a97175a035c39290310be217cc15b813918c11c9654b8bad01ae0594181819d25ea31e417681f3046a3f1c3928c610df64a520b2c14b02ca32ca989c57106120c5c12d8a97056a4d1c9898baca68f17c40ff8fe9048e1a2c066903118f14c4e2b8825b06120ad42f882b3152e251406b903125ea04fc0988135050e3cdc2178d769d4334bc7508e589e6f0bb495d8117211d3a8617685fd80ea41622b8ca970ae225144a08c1905fe4d0c18581ff062e4c4c3518c791f8217f4924909b094212ac28681b9019a40c42ff8c6101be3c14014893f831e157c11245fd983215c454b82ff26860c2c18b93130d4631e47e09003090e15ac28491fd03821f5400b807b00e21bec0ae812918c21224214814708da11bc7e5910124f9021e8018f37033a306417f8b07127e15ac284851b23fa070472c87d100ae01ec03880cf0e5e3aac6ea82a10246021c04485fd1d413f060ff82471fd203342b58fc124954c4e2b88a9726860c2c18b86a718322c1c63a82c106160c5c0ff894518e214546978f3b262649242818248a62719849899167139e064466d534398320bfc5838bad25e2035c94f929905824d0663a86a318f24c4699f8c70a53f3c749038e66a3b301c40e046ff89fa162a2b8c94512822a5c2b88309062e476463c83070dfd47662b881852622079c0d5857104b646dc0c289450612198498881f109aa079c0d8819d152e25045d6830301ae476465992cd05da187c0f982b7046a048494f5311830a096c730c145050d15c654b89451282306417f934d0ae231e437fc6a718e24cfc5d6830b03fe3f540c28e610dfe4d1a730c18503fe08942a6802b03d23fa429685270a824d04611c66324b51bfe0ff8fd50082061411281af028a0a1c64185411a4115c654b8c1905fe4d340c281c5128a250410582690cc20c343518c7518e2308c0f381f1033a140c2b881ff255608947ea854d09a600ac9898fcb19be426c1298117019a41042f881470242056437b82a48ae330645d69009202a4c4406b805700ee01ec7268e5b1c9236bc14c8129006239940bf868b0dfe39848328571068d4c465d6901501ae4c42611c185184627b60a2809f051a0a1c26a90fd13da338a611c185128a25040f4814501360a3414382e104be09746718fd51846337c9a19042a69b2a5c0c2831705b20b6c186830b050e3f5463c8bad020602bc8d686f526971ba40a7534986b2147a9a3c1f10c9a46dc146825f04ba01249a08cdea68b07c40f4934380e242729a0c1850a5a149c32684bd0a82336a99fc573235a3f067e091fca6270c4c989533d89063f3a99dc2e1050d4ce61d3866e8aeb07ec2ba8236a66f) (ReplayFast.packedGroup 6 0x32fa370c25b255e1ec409f81431d4204d409882870dc20a2a965c25b00ae197c18392b9033a4b2c06b91ad02ca1be4176872320723222965c16d04b622bc5d48bab0a2a4b1c0df92bb002e003414480c3032202dc29a8e28a58f14342819042a577177c91585351a824b3295cc487060e096c15a92af251b17c409092d89cd30c5c17d8309170a306c99f8c14996f0f8c7eb4085851e4d741478085033a40240de91c92416481c0dd91570a0601ec68a80d71cd102161478085235232dc16085f51e8240c493d85151e76496e27f93590c4d46a65d78ca718ed32de17f8c6f1756067c392408580ae0bfc2ea86a50cf219dc18b845908ba15342ae855b05b20a2c08186510cae13fc29b858b010a03348d48c7307c632da8d4c2ff24961bd437486b9816e053a042c6b907ad015e02b830b01093c4e2b591fc810b015c18680849b630be40a8408580ae0c2416d82d9010a3c4c02b8309010a40249ae81bd2392482c90381bb22ae140c03d83151b613c4e0c28fd5050e39868808017202a051428181f08ae33c4c584408580ae0b64730805706120bec2b88085170a42c65348c1b1e2746b45fd86f49ca30fd430385c91ca1353617c8ca4810b015c18a82fb05b215c485880851cce35349638bae9a9b015c18a8f1d00ae0bec16c8571033e2924243934d1aaa0a7c789408580ae0c5418480cd010a35345d74085819a015c18a830905f615c494f80cd033e0212858cabd14422c2494691ac9cc3061473081e69f8b19343534fc1828610b26a6c19f253d02165248085249532c61838487216247f25fdc2f9222d015e2b88bfb00ad24fe14684d3016305140f8405780ae02c449f83170d4e198497a4c83952629a454a8515235102c60588057127e0c5c0ff86a718471624820850d249127b66119080927f015c18b86a3016205b42b8893f036e27b433292f493db096c96589ed056e04fc14585c9097a20c44a58307090e35324f6c25b0be232c44189377129524fe02b80b103fe24fc1268509038207fc6f1800d003a1604049866324b641146bb493f8162015c18b86a303fe47fc49f89ec810b3f0c04249eda3fe140c28684af019a05b489c825d02224aac782846d0202050c7578b0914422b6c57c85ff206124fe25584a1127d02c618b89ed00ae0c5c7f485710162320a6f1c00d002e06447e24c838b121a9a5fbc3071f8102c618b80b10d4607fc1238fe926c22fdc584894b128e1b6c95591390b02161c0c78117190502c612d82b501624aba5fbcfe90ad64aec0428fbf23fa20c453483010d061b6c2f88de30b02161c9aa8bf7027e4ae492d536183fe091c0668fe90286051495c92af26aa2a644a5894718360bfc0428fc302be12142c085870796318c25e860708594d567f4856b03fe091c0428fbf23fa29a41808d390d062a242f89323879610b295dca2115b60bfc7e052af84b60aca6f1cdd51b920a5c6f152a1a0b20bb2931c19f1b9147869488ec0a34f1f2433550cda64637927e2c0c3044502567df8d3880af15c45fd8057012a15c272ecdaf1c1203ac72e4e6f88b211741eb4c89996a49cc11a441d96064d7c58440959d3e0c5c20e825b012a0adc2f884011912292417c8d550f9e35645d786a317522eac65dc5151f89322618b8e9f083a096c04a82b7080214340df8077003a05b46448cbb04b632fc17c91a71cde16c49494cbf9b5e32fc72c4e6f8516040c08d8e6f01ae469453f4e6f9cde3962200c5f104b610049748a210c4240c45844c8984b632c430a864b259a10044e9c9d31911025612d8e9f00f604fc09c8131037e0a1c20084af0a06063c84780951d5e0bb2789c6f502b93abe6458d3303b2350a20ed02d033a06f48e4920b0376481c281807b083a3abc5d58abd170a0b047a085f722962e7a757c6a326664d9220ec41d1d5a345406b91a714d2452c1608a890bee3d02756cadb25d2392494c82991cc9107635187eb26ba0bf468a80d724f62a648a580850ae62a247df8eaf1ebe10743434e9fa2ae01c412d93549c8336bc6d580e71bb536fe2f282889b7b11c41eb4d159b5e4a6465fc1d91cbd015e18b805713db06140f389ed03d12fee0c282f917f646dc14385b102064a825fdc2f905c2338c7ea854d197d27b60c289ec80af15c402b825b056a0acc2f88bfb149222bc455825b026a04fc09882871aaa063c3e780291ab2052c5d7866125752fee02b8bfb0ae130066e48e5701ca388236dc6db1a652fee12d82b302860ad418b8135027e04e409882870516390420086e11a663c3c79e82331d411b860c886db0dc22fec68a8e571e6e035c4184bfb839a36bc1198dde8dc336fc07146db9a2e07346454401a51a4aba058c25b0c8e498a02bc5710db6015c5c28a49157a0c5c17c80b117560b046ea8f0f03a23f145d440b185fe1a8c5d78487010a3f0c7df8d3502ba356414f8f0e810b0be437387bd02a23b048f0866f020602bc145854d05c2089a02bc3170802021456d8a6901ae2fec74d83170fd6305c5348adb00ae01d40588f0f1802051a058cc1715b602c46e481d903a63c5c75f81910dc2306c24688e9a0d214d4472c4ff0d391b8618180d7235a40c437a86351d3d02c606b88e911ca073460093691b7a36dc05780b3016203e411386ad05c21b846aa930702590216134808526f64b4c0cf8dc91e1e)))) (q (q (q (ReplayFast.packedGroup 6 0x306a6d7cd150baa22ac4578daf1bbf1a846ef91f29b5f0db43738fbf1f862eac5248baf090e0c1c0ae81211ab217c42fa8b850e13096c3844d1580ae22144408a37163a035c1818b5f26be2d9418686a11a2a057c37a86f90dd21c8c24686a1061a1a6c2b5823b059a329268ac47b1bbe1a6a65ac50d0c4d300617a8cb28f0316c40df429b85ee196418180d703ea02d41b686e70dda0a6c38d8781182905962bb820902ee07d405a836d0dce1bb47e1871b235a1e0463940d180ae16c496c80d102ca05dc600825b1f8e32d40fa81bf0376318417a92950dea1ba438c9061252d32d602b8b6316aa35549834c0180ae16c496c8177060630040fa81bf18320bd49848cb38dce3292600c5b100ae095e5b182f92525059602b85b125b215dc600936104b60c2418b86a702ee191c06b82b504ae06c481c8165016a18b465682ec980308246008c8998f24c4454b4c018aee07d410482f702ee4c24373927926be41fa2bbcb65146e4d7c5af4257841206fc63c8a971966096c95c91ad033a1be43918c88837f4a441b640d5a51e0842068c0570b624b640df80d1019a095c06a830d062e1a8c0bb8303268649bc2ba840126b115d696f8b388803067c160929884af096c184857502c704fc14340d580ae16c496c825701a203340df920726c2067c0b180d525323afc18b864d04b3075478b41bd8de2469a068c057037e16c4068830d25b205dc06b8303037a096c1438145027e096420082b6837b06f49ac8ada837b393472c8259038e455c72b40d180ae06fc2d892d904ae06f418b830901a106f67e2817701ae396472681d51cbd05de9738a9682c70b6418a82870236058c0de920b095a128428181768aeb096c9578e71056d09666d78e5903a6393212bc209155a2c24510932106d908261818305153106ee05a8b6282f302d45b240d5833e035478791a902860b047538a95053240c20bbc6550bc903460df805705b20bec14380d1019a481c0bb936126b2058e0a280d5833e498c75f81d31e1d03460df82d9050e0bec0bc805701a203540ce81bd0376140c905807b22ae345475640d5828a3002068c05725d208249aa936101ae03540688162841316c402b92d882ef2e145d7830102ed05e602b80c682ef2ebc52492b521d2492a0b1c163033e2a5c51b882f15324adc32c82f903ea05dc0bc86e70c061c7c12b82590aea08dc35d8577093d06fe02b84e3032e003c006804500964bd4141817301c64dd465a86611aee0bb410484ab037e0ad493b8e9b080149de93d935524ee2eb29bcc459081532d69ba84e300ae065c007800d01c6011402592f5050635dc18b86a71f8a191c15a81bf0956082465a82ed1d5e4ba29bbc46d08be102a200c401160d32d66bb8cb505d94dd62718057032e003c00680e3008a012c0dd8c00a6cf2c7495a80b50dda1c6c10a5361a566306c53486e726bb0c147e191aca6b32c1c5568a210cb20be41b681f505361b9a9aac0d7152e4adc51b82f90dda02d40fa871b04214bd618481bb01c6300660092f5157a2c7405a8e23039a36aa97acc0125ea067c55692e9269b02d470452f595b629a406b8e9aa5b32eb458e92b50de24b2e3e48ea291cb13f447252bf83fe08923cfc3e3060a15cc3cf4ddf8afa377a94ecfb901e947be316800d2121471e80183d693db27b476b91c71bb927b64f681d103ae3afa8f1c3ff0c8946ee1a48428a36f05cc9ba4e6180da01c41234085826a478a02bc057010a0614730830b03fe0c5c8dd8fd5044a097c2ae8671051a430c880824d048e008c01c4e6180ae02140c291ef062e1a84730825b236e0a1c8dd85cd0bbe05bc101813f255e06cc25e8937115e252c182933f1061398602b808523de0c5c0c2929d0ce249ac730828ca53b0614671822519b60a1c10185cd0bbe05140f381f10a06024c80a51ef830a0b6416d8309050e39867ea8e61028a079a8c9d193062d378e17e91ee9907379478e81c91dc127b66e081cb1b91216e19d9141009a088a042c057010a0c2c18b86a10cbe4aac0ff929d1906217442d8b0914422fdc89c824d0ad614242c091fd24561f3c37486b902060a2c14682e3032227b2641c057010a197c97a8c829a8314546a04c8380ae02140ff830b062e4a7435086a50cbe4aac95f8c8302e2097c96585090382005c00e8de30072030c7ed52cb83fe0c2c84d9249095e44e294ec18f23724a72641c1ff1fd24b2c96c8c8317ee31dc8e98c72a627063c98f52d9a0d2273c0c88224a5974b1c5fb8a95058229a2963cc770582306a95fc1ff25060bb295dc5d519ce15342cb83af0a22114c989864e9e6f02dc71c4ea18a12162a74fc6a1062d021602b80851cd31a8471ec30d062d377e2c1922a9a934b342c5441d957a4ba45108b09160602dc1818cb72495021602b865f010a20b44188a49153228845498573083a29a412d83091a8a0c5c53f86a5152a14546a492c7037e4aec00b800d0512030c0c89141016e14d471e93289a93096c95787b1026a04c46a48f36883b2884524828f033e1b8478782c1152a1a9418b82d9016e1072370c1bd2392455c2818ddf1e7a07647a9441d9e1e38841608a950baa339c1108288810b021420e8abc810b021402b865f1cd21a9418a936d04b64b2c5d78947129631dc63980d70a2a1b8474f92c7037e4aec03b8289257e) (ReplayFast.packedGroup 6 0x19e499b845908ba0b8412d86d901aa2a645b28c7318360bfc9ac92d881ab015c05886a50baa02dc063933704b60b84673854d019618c4068830b0cce09a46578fb91c6e03540b98031099e0a3408b8ff51c660dc43ae83fb0e9e1eac2e140d581aa08527dcc0d1061602c435280570baa4cdc170825b016e32bc02b80b10baa19e405b933704ba096c170817108ba1164673854d01a24aec38d821502e6074c146885d022e44e47dc4caf8162175433c845d08b2339c2a6805701a228dc5af8307195e4d660668fb9a62a094236cc0570db21e965b28c7306da3ee405c46d980ae02c42ea8679016e1b6422e845919ce1e9495dc6ed06d91e9636b80f501da0f64066931507a51b6605885d50cf2117422c8ce70a9a015c0688a3716be0c1c1f18caf01ea033436986d50db209447df87610f4a15ac95d53558692452a8e3c197008a0a1a7e9c92709123f4a128d1c704a14d1e8448b549ba7073c6e9533792720a2426c865681730f8c05c80f4a65f136426a828ca64317c4808531186924bfa972d2e516c94c1e17c8cb2a5ff122499b52fd8ad6033412552f3896612ac31552d789b6158293bc50d0c5509063458240a4cb08148fc51e782de05b4124519d9612415c510510585c2097483c50e789161a7283fd1fd060e121c8ce41d783ae37520cbc2871cbe065a83cd139048e47e48f34e29848e39740388e4099573054639829d15252bce0d7824a8f0317fc34445c984b617642e4907885231994873424184820ad2058c0b104b649dc068830b062e4bfc54b829118ea1e04353868b056e0ad409f81ab2086459c145478181a20c2c18b927701624bfc54b829100ae06ec4a2894104b61a9c330878103e60b9c1028cab15e641fa655c25b035634f415a813f1cbe4862579cc7118ea251412d8b070a2a2bcc90c82b5221a410a579ce5f09aa045c0608e288f03096c1858249049a06d4979429184b6034418586a318f2415c60042838b02161c25e423fa5fa4c82058c0d106160c5c3c086a70b124bfc02b81bb128a2504068830b062e1e04353866124ee44140e280b1252e4c846bb8e2f24e64c1c57940b180ae03443c092ff0376441493b82f506160c5c0bb8c1905fe25144a086a70162033414181f3047e4bd47108cab1c460a4414a86b325ad0a0e1858249035e01dc33090410b4a4bcc12e82832272026c0f884d524ca12f2979c30b05da05246bb9139085e4bca058c9450cc20c2c126824b05c20b9c0d790410b4a1edc27180b0a20b31c463a8c1906162c1c16085151c463cec882923309aa443408b804b26760922983c25d227102c672f84d501614bfe85b92768f03015c068830b062e05dc93b86a30f02306463c82f51e270a743738ee4853b3efc789865b05fe3f0c7df924b053a033497f86028f03034418583170d46015c2ba93110f0215ac1b690890dce31cc7df91fc8f03034418583170d461e0494b8057260e4c8618580c525ea0932988c0d106160c5c35180570aea1e04919930785fe02d41b690891c461b9c69a8c72a5ff07cc1265233a5fa4412916ccb504950a7618084871ab20a740ae4af3861648cc126824b245a0b841458103022e044408d8af3128a479c5834af395e606b4014893d234a245a579caf30b6a2c128e7c663239d4bf6024804b05194bd617082050182012497f4e5d9cba0932882c0c50182005c102922d1cbb091c28481c08a93175488240a981521522720ce411cba03940748e26a5d3153433b52e79f861c7c0ac82350242067415952d98aae02e465751f18172331a8d7c3d307a20e7c8d751599cbe456414351578f7a19ba644c209191141869978c76a0af121c1838fc31f7e415a72fc28709c60a2a68ac5f108611e7e06b91f1235915de2bb8b1c8e3b0a2426f89388c6b07a40f880712029035638e86c306d903468ab80d10c6a1e7c35092d905ea02d40fa906101aa094c12d8d150c06196c72f8c72a5b31e7c31a805716be455c3508b6526be28da3e6ce230c8238ba3cfc0570c6a455c06886770cf2153422c92cf16be0f8c05b879f16ca1f3408186b90dda1b5c07880d7146d1e7e05b879e8c6b455c96c86a10c6949ce93980d48c6b015c58e92d9016a0bd48ab86a514922ebc5d580d100ae031c6528e231c5e1b9c31a92e39f7e356296fc0c71c554b6602b8b1d016a455c06886770a9a0db4376871b042a05cc96ac28905b20c5a967c2f5016a07d41b6928f042d4ad60ce82b4a52f045c97e422f85fa3efc395822f0c054a4e05a81f504214a462f88682a2af015c8d380d102ee0c0c93b82f503ea41fc8ab825b26120a6c60c527780ae2d8c5af926385f2484686091a985f2434a14dc29b25c5469e9678baca2af02d4830c2f50dce1c5c83092d4a0ff02d406ac2f505120a2c0b980d520c13ab63018c009cbf0db4376871b0aae47aa6efc573047536be28586269a2b0bf41828c1a81a3034468a8daf1cbe3ab441688311bbd3ab6350830d03ea035c6008e9b86063f0c38f815f047611ec9a34e5f9a2a36bc0fa85d500ae082472f825b06123a6c54c92b715261b9c2b98fbf0e3e08dc341819d24213a6e06b81f505ea02d474d8c7306da1ee437386ed0e3e1c6c11d858f042d3a6e8d686f50dd24d7c93c4e5f8412397c54a8a99256e2a4c53486e71f7e378a72fc1f505ea30047e19309235a)) (q (ReplayFast.packedGroup 6 0x388c37386f10c5a3f0c3e4813500ee4a547ec82b90c42317a882c30301ae0b0c63780b72209056617c86a7194a082437386f11f861f247f6815915324544549415981ae0562392c68308f62a242f88724a2a315cc37386f11f7e1f247e7933d0d063fb423d8a890be229fc392c1392195056694a91ad02be0564631847b0242313c30a90ca8013021c70e8309062e292400486a317560b0c246872480130a3c35380b7175e0c1c2438631115a0be476091e10dce1bc42d985bb1f863efc3e4815f02ba35648fe866f01a6106c0044e1d85f20c2418b805716ee2f9452d8e1d0d4632ee65d8be6a2631364114510585f23b049b486e70dda1bc40e6871f0dae1f2411e80f11fc7163c3374fa382ea4a4a697c1390912432a611c5d70cad021e04387eba5a62c1a370c2f1021a05422bac10d232d15c617c86e90f7e1faa043c6e10ae2015c185857517d2306415e85e903fe34bc69982ed184631e435381ff1832015c5f48255152e2fdc9b1808718c2492425686111e0a099a2f4cbe916c606ec0ba8e230bd23b3a2bac6e106163f8c2ba81ff1f463f0c7df91031836407c53451038616308a80fc307203d42c67ec87c70d8635327f1c5710dc23f8c18590b102ee440c351926f0b6e06fc12b510385e64b94860c29d196542c6179830b1f4642c4611c1ff184542c69088caaa0f30bfc8814ff3994a1bc43e4925e9fc7015c52d82f90616015c5f29089165607fc7d1829d17d6308e61185891fd13e8e17c86e70f7a1fae7608fe30cdd1bde00b800d01851b863709343152d1b862b886e100ae2f0c1798b850fd6305c8608fd88dc315c47d183150dee1b84351848d0e4a067c787920b23921a72392cbab175216dc28a8f3f1e76135447446e18e4a067c94c8f0f01ae49ec370857315311c961798d2f1a6629249b28baf09121c9479f85bd1fa72e541f88ca51f7335ac37347258d4e015c2d886470e4a3c140f991508def015c5bb8a5b0dee2ddc52d8be701ae10027d1c0571f462f0c5c287eb0586305a7d1c057057a0b045bb8a5b17ce1bde3518e1c8ae3170c37b8a2115b62af417e8b07062e0c342b846f78b861bda79bc057165642245f24ec580ae3cdc5bb488580a63b1237bc6f71832015c5f482bd25e22eb444292989e6f2c740ba93668def1bdc5c2831705f60c3485846f79e6e3d0a151c129090a0a8c37b815c9e6f015c15e8b7714b6067c02b8b7701ae4a7a71bc4d50bcd38c67f9827c8e4b015c392865926da38c4104819f1c6e296c54c8a9305e615cc8d14e378cb2035c70e823505e609548b44e318cb22ddc5d782f304aa0c043da915c9c3b015c5f5935f17c92bce2eb84bc8e4b2eb463c83050e4906f617c81bd1d811c965d692f118f22a5c3928c70927f089c112804b1df5221606b8a968e3b008400980c28aff0c9c1908408869b012c0248286847f08fc63b85f718c508fe2fa85ff18bd06b62bf913082f30f5c083c34907d903b62a183d681ab02d471840d18e3a19f2062c01524560a2c02782888163031c79b405781a202c402b80818d42402a02bc0d10616035402b825b1a7a06ac0a1813f02720ad49208d0d0515015e05880d10616035418b86a50cbe015c076854d0ce200ac94b8fdd110a03140408b65129605e488292728103015c06880b101aa0c2c18b86a501da19c494b8885018a197c2a6802b1fba19cc04082e104ba041c83c408181a202c406a830b062e1a940768671252e221432f854d00563f74339828b05da04fc0a28111040a0204083c83111d64d8c7e94081805244e40d68081049607bc283834d0a6503162a6802b061608fc97a8107018a473c01c8246910b063449f40ed80ae03b4639817916ca1f360638af281db02dc07641078046005406040ed816238a40e2865f01a2015c13480c71aee3f743e68885110621fc51b8b3916c24b245a585f50f9e40c437480cd01a6033c35c810702161adc382817f01da0b8412e9079049a062c94b909f1c3903b6058865f00ae031c6bb8fdd01a20a4407647cd80ae031c3e68e229c6b0a7437347cd818e1f34579c5571c551f3660a8a9324f21e961808d350dcd03b605880d100ae221451b8b3916c24b242fa87cf20621ba406686b902060a2c72f85cd24560a0c57940d581a20c2c058865f00ae03b412d87cd01aa2d94584817905ea0db4376871b0f4a15343a892508f4b015c5848b6506da1bb438d817918e61e942ab8e3503a60852719c487060e057206ac0b701a91f3612d9159022e04fc0608fa3056e052c10282ae81ab015c0638e2300ae031c05880ed04b632bc06a80d10616197c6bb8dab05da07cc3e682f506da1b9c376919d0e36074c10847cd81a202c412d8d770522197c7ee8057110a28dc5b092b9036e48ac3e640ed81aa015c0768b0902f24b1c36cc0c71c4503b636c80d501a20c2c0588fb90ce202dc02b80d12466388c38e82e10a9a015c71b8e3301d93ee606a80d10616015c06880c7016e38ac7118e3705ea0db43738557195538a62f086d388ee19f2076c05701a21b4c07680f5019a0f647144e3796722ab41608b609c670bd41b686e70dda1c6c10b821505a2074c96846d38da61b5437492b725660c1c69a4caf828a471a076c0ed0da61b547e186e9256e1eae183924a8db303442e1c30b062d035602b80d1061602c42ea86a519ce) (ReplayFast.packedGroup 6 0x7e61858cbe834b02cc0bd8217018e02d417a86a50d420c2c02b8e23034a07e452d8beb1e262f0a0fcc0b505ea0a740fc8ca4834b388c35286a10616069452d816517d506960d58e21051e08ac1d8810d04ea09c47178e150ce2132c90e8e2b1c4a026c2648dab00ba0694385900521d60e8c1ac83ed1c4d0a7660d82bf18ed07e63738fbf1f86196c14e82bf14d20c1c80f81f303f10a7654a829d182d0ec60d582f5029a0ec43738a950ada31da1d8c2f5029a382c37686eb028a1c6c39481e71c3a19040b9827e84af169431342178b8605ee0bd8b1d146e035c5af8057165607ee17880b7194a0f8c7dd41f7a60a46b20bdc0b505ea02cc02b817b14b62f945bb80d703ea05f45f586a1061a3a6c2ab871723d505f6181879e82f70bd405981fb1752085c0bd86a1061a05f43768ca482fb155c360848d0d3615ac8ee417b85ea329405a8baf0cb6292418381f903ee1bb436087630e361b5c3738fbf04ae034c06788ad1152155c10a817d02f60f8c05c83b107de356431c859c87df121c18386e71f86057437686c11f7e0fbc3ca85510ade127c6ac8d350b3a17e41b984948aa31bb436086e71f7e1a242cb84eb06e6147a1f7c73b0d76048c163421783f62ea405983ef0d420c3445788ab016a0bd4246869b0d32160c2be867b08ee0db45ca86ed0dd6155c1f1810d0e361d8c394821707620b541fd827c87df07ec17a80b3194a0bd437386eb1f863efc39480b114922ebc243830702ba04843528d5920c217c42f985f5173e4db42448309056e432c1298b95053704342dc827c84af0c1c24382f5260a057a120c501097907ee05982410d420c34246869b0ad6095c0fd830326062a4a12bd27b0aae4b3a120d0bf0daa090454c8c7301ae47c2120c1f5041242fc39086f50f9e0bd48d68a930ae608dc0ce836d0cb61b9c301825304aa29a41849291056907ee0fa90bf22d507e61778f36837747ac947924283471bbc92140b381662d8c02b8a97037606d40d18bad03f207ec60c8be920161a8c63a82bf0db107ee5b18a9703462eb41858945035607ec2c4824883f706ac17082e721a234f47a99219028607ea11dc1ab19fe092c170824083f713640f341f996c6068c5d6830b05ea31e40b290c11831068e17a81f501ae0c0c6008fc30e3e4c2494a87ab02be08ec60c8c6118f211ec2b581a186124cc20bbc53103dd059618781ab02ca1bec3ea8d5923fa17c42b5920e82cb0c1c24387ab02ba033409091e119fd041635186988167059402b8b2b04ae02cc0b28a3702ee2ce43a880571656095417f8b65090e4d8c5aa8489260e3f0c7df8d3502ba35642ba81210be2432c5a540b382ca05dc58e857716be015c5958257061a28dc06b805716562ce412a82ff110621fc17c86590d464dac127924716aa1bd437c86fb0dd21efc35987231d8205440fc81fb047202cc08281a303421adc14d85bb0b661dba14dc66b0aa21dbc2fd83ef0b4505de0b2805716560a6c0bb415b82b604849098d3d0d164a1a2f4c6a3062d05de02b8b2b02ee32ea14dd19d04af2d842db825682cb465c0b2836d0de21f2414d87510bd10a6e14d91a682cb05948d3830b06da1b9c17c90891955465e8d19196a3c30b8469e51a386da1bc43e485e9233b0c4430786a324e1465e1b681770dcd3d4e96e8d3c82ef05940bb91a7061e15b4972424384c234f2054c24301513cde37386ed0c061c6c70e45e98bd23cda762c2b5033a08da70ec2d504d608423a8c6a3201517a67ec926e836b00243f54087836a091a004c009010e0c2402b8e1d0ea22fa454b82f11ea617a41618c750d463b127a9cc7100ae2fa41848f530d4631d416185151e7645a426989cf221a3fa28b4c1ff1fb608940258fe789b206627a9c05717d20bc4762cc79197f15b465947519c3a0024043830900ae1d440bb8f37197e4b94351926f058616dc79f917d1d9e05d45af8515220a3cea65fcf370ada32ee37382f319491d4670e8009010e0c240ff8ec50cc21a8c7f3805705f232ec65f82f90cc207fc3a8866f1fba0bb43e382630d863b040578fdb0446137c0cc8015035a09241579040997f15c436a81ff00ae15347ed8225015e012c76081990de2136427287c91fb245449b480f1010602241ec85930b1e32fc618839107963d4a8a8c0cd201f16248074fe780ae2f9463782f305863f642db87c30f8e1ca43618ec1015e35dc7f34ec58012021c18492631d893e8e0a281009d8b2a4c1688c729c3b3a04043471596560b0c5b0456d9f863efc82b82e1203d0b460ff85710f9e1bd480f423d86124b0a11cc23d05a208e20fecca5060e1b9c0fe8fc3019e492a22ac61502721044816842c83fb0c1c17986590dce1bc47df90570f9247f4129866f0cda15bc2b686030aa216cc0fe41598096066209ac53509aa103a004c0870612015c004813517d22eb45b18a9705e23e8c0fa80d706061c5c38d92e71f86094c0af84550e2904d602b813502ca3a04351926f1e6e0b0c2db8f3f22fa3b3c0ba8256826b2c74762855517510026043830900ae0c5c0048be9175a31c454b8c8901ae1a8c63a82c30a2a396479d848d11ca14d426c84d3044a0b842fe9039056500260438309062e015c70e800902b21a8c09a8a93152a145416185b71e763cfc882c4d50a6a12b42f34135a20a02dc06b8e591d82))) (q (q (ReplayFast.packedGroup 6 0xc1499f8a9505e2329428a91b50dd909fe05b929d194906d645681b5001108e61788216801300241788ca50dce3f0c11c81ff06161544549423997520c148d68a92846f0c0435d41b58166015c04788a9062e0c2c10882f10aee02dc0da86e70dda1bac38f86c10e5208dc7448e23009245248804237857a074c0e681d9170a15cc182823704720b54074827f0daa165a108c577016e1bb436b83e301e906d62bb810d0dce2e549ae8a7e832b0c148d640b1861e15b2004c883001202c205cc5b517ad02c602b8be51656155c05a836d0dda1c6c10a86d7159a02c40e980b88013002444181b50166015c38a80b08013220c0048b1d115a023c5a586e10dda1b5c02b8195016602dc058821107c6074c07a4b1d910606d60da80b302ea015c0ca80b5042106568be81950ced08460638e1e801302cc5af81750422002236ac5b125d108465af80b500ae2f94178808f189249e408686ed0dd61c6c39482150422153416a86d4915b02cc441800891530c2424f4883838a02ca43fc2331e39013e02782228fd712246b5479f8f0217b23cac3f508e91e0630383f5084d16a628585a88ebf0bfc1838c1a8e3307d417786b28df3128426f863482f312240bc902e84db0c3c0d58307090e34f494682b484271c64359826d042508d637a86f90d661c8c12992b504691c963928b630aae31c2392c5530ab22d7a2f4c5c50cf1125626f855e853b0bc424a86e084f3008400d80e281df0c4424682790afa1a72059c0ef053a020405980ef053a1fac02b85e90ebe0c340be82f10e4a31d460c8a9704aa0afc65282ff0dce1cac82085890be247347f4475f8b121ae214ec0ef061a3a7c077829d016e1d7a3b7c5b918991d7e02b8be905e232945d68a9701ae1bb436b8cc718e10a763af805705391d7e0be872585f2329437887c91fb2498c63747218a9a08a2369c2fd230517a65f4829da4c62f9213cc48d097a187c2c1869c83371884865417d861a17a2077c17d0166066c584805717d60bc40ff830b0e42197c24f8a990b8631cc0778c1b053a095405b8ca507c61b9c37686eb1f861d8c394907918c6122413c854d0ce600ac1d782ed073611d42d6c5ad07ee099a13cc2f1257e05cc13c827b021a16c43698c4e81df31cc02b8beb05e207fc0d58cff0d7203342b580ee8e4331e402b8beb05e24844639419b833605f451080b300ae2b342cac2f103fe0c2c2ca470b927e19da168c30b05a11bbe13182b48db311648ad46b983560c3c7f4466b84ce16ac329441d8cc6099417641fd803e0044061419b82fa02cc0cd85c3061607fc02b81fd0d4e10744658a5b17ce2f945e18307090e2fdc2a885f526c61b9c3af90311ab22f7406687d50912426c37d815d024202dc1f186b9020619ac32f854d0aba19cc01c802b075e0fd41cd84748cd74cac95f441d83fe0bc420e8595996615467e18fbf203d10761788a69152a0c0412a82bf0bea32943738fbf0e561a0c150856b033a3fa20fec30b03fe015c0d5816519fe3fa452d80cd0ad60bc454980ef816e0f8c65286ed0dae1b0407780832482079c28881870b2a42447f0419b8616127c02b819b17d20b4452d419b8616127c0cd81fd05e210748608a96883b0b447f941fd94d20b4460c419b8616127c02b816514b62a5c1788ff282fb1074335819b02fa2924243830700ae2ddc1788bab1752329405b83e30dce1bb47e18fbf0ec61eac0ae91fd1ab2471406681210ad617c45cf914b09120d245c783ed07a60e6c86583ad06562e520bec17d03f909f6374857682fb08248d686f50dd2015c65282cd05e205f20fec05714b60bc40cd8ca5152615cc54a805714b60bc410486e70dd63efc38f87291bc61a0c9b685f1061215440fe8a7f0b72043431d827c83fb15cc9ad87251f9d066e02b819b14b62ddc18191ad0dea1ba402b8ca5059a05f60be8be4833702cc0fe819b14920bc43528e81194a1b9c5c28307090e3efc3528ba907c61a1469a8f770be23fc41f6419b84121a9474085770dce3f0c8d6819a8dab19dc2d8827e8aef0bc4652419b811e08241788057152629a453f857304aa02dc65283e3021a1b9c37686eb1f7e1b5c39480f101ea033404186bb151212240cd853106660fb42bb92ea8d77120c3c041fd83fa19ae5d78a9900ae2fac1788c73194a035c97c41fd80ae07f45f48a5b16ee07de17c830303ed07f63358bad03fa0bc452493650b4612247e941fd949202cc17888ad1152082c18481fd175119ae17882091912329437386f11f861f248d6925e8bf709540bd45f98cbe11dc1f883c3085116ee37486e08b471b847f28fec8aef0cac7a2419b8aee07bc0f8855b03363a847164577811e401c33b845d0b62174413f817303da40241e783d707da142480a8395001a0cea2bac187013607c22b7c16b02da07a2047c477011d154616a82531d89127e3528316892b043471843ef8dce1bb47df86c1264909be02080c2845f12842c541a58f7a1b9c178815104de45720bdc65b0bea08ba059c0b302f602040d28b6500ae2cac1788aad02f602cc18583ef1672170c51b86a516c2085e2fa821687df2d940b28a368763027c0a3421786020afc12a84871ab240c48fb87d1019a07cc39791cd048d069605982170d4a1a8417a81a516120ec49c292ee8763069451080b3042e1a8458482f502f6) (ReplayFast.packedGroup 6 0x14ac26c84d70a5a134c21082c917fa02241f481c7084632241f68b0a88470a2495e825b08464d441ad90031bf9322632586490a561364269867708420b245fe800907d217c45818a6097fb19dc8c992d5168e32245e94b038902123c8238d58884310845fe864b1606300e21f8f9697fb192c324852b09b2135c1648b030842300c5fe92bd0b7a2f3a5fec64b0c9214ac26c84d705922c0c2108c03257a2f3c7cb843318563dfc30a82bd17f9300e21183fb1c0a3c340e98f7e88432c0c164852d09ae136429586490c96387c21044239e1237da210cc03081e040c98c8f9708422f3c17981510dd21dec1ed848f08fe11f461d860d185510867cb9319081e040c21c8dc701123ec44e389fb12f6108c21082f302a218343738d6b141d371e8d88fa91b8e18541f8840908b210a41f683db2006373a8d8c7af202e3ec46e383ed07b6373e6e781c71bd53ec61b883651ed2074c7794fa99f52371c0e38dee9f534d446fb8d7106b637f2601cc250be23e5c21c8c410c2a18346014f7d88d611742044e1f96060b2429684d309b214ac324864b257a3df45ec919313e22d3400b8175016a387a7adcfa907f63e3a1edc3e107b62792601cc2513e20f9c62a8f5b18053e5e0048a029efb135c3248145081d005e00b92529eb70c0468cc47f1a313c2677e81d31ed52c0e2a98b0296173b547d782731eed2c0e32584d31eb50f766b8861520050b2629684d709a6136429586490c960b241ee4afb85b60c5a164cb0b05922ba457a8b0307b610e457d860d07e2483c51191b116190b262a986311f623df47848f9704e600fc16490d496172c2c923855307f63e5a585cb0b248f2ba421f8b029617154c7d843dd8c92134c325852d09ae14ac33b8b0b15da0f745838439087e2bfc57b860d07e2289c589920f2363102422c91b0a48b3c0c1ad8efca1f348d42af866521f1490e12d90bc9a43097c1418d20811f1a9404752418b0612341e65223860e47123ebc65b03ea1f5c7e7520385e205428fbc077248946ae8d583d086bb017c1ae46cd80621b3284fc647213d479e06f9264840f1604103519985ce46640154d1d860e347266fd1e719bd15fe2439222883b0c048fb412b80fa480a08ec149083903f62ed857f023a04ac07e840ea4673f24143521385ea054a892c1392249484608d931aa41f11fc2408a28988b10e421f8c44a17f10e421f89129dd704447754f159bb6072478a4f3589fe42fa788cdd71e22073479a520788fe120423e8a90a3eb138419d51f188fe12044c051eb89120f5a8f0c0d7255914e679b8538a39b02bc0a751cb88fe35548dac77b091d32de244842888c7118c65b4017802e003406051b19ad64072716ce2d091d46b628784bca35740bc1ab51a7a02e109a8d1d1a315c610cc57251a3887e10e4578519788d61174206518385ea054268ccd19091d45de16c82889ce701dc739517588ce11c41e6516ba6c628528b2c2e104b6492208ac01104ba04540cb4ff38186063c7f9515b860e2b128a7c04d081d452631384309dd70fdc7754e73a40e39cc85c50e582724aba85fd24f0861428e1f08986a1333ce46ed81cd1e29418626a84d90511279e1ed89e6a0774264152501f86da28fa809c30906164022546ca8d0876110453e4a8d950610cc5464c6b98d610ec2208c4698d731ac2198c589fe70894024933a9e6f05ac79b4fe1890240ea7e9c439087645922b3c4a9096e159a7ddc4df22e93bae12e8eea9ea7178c1444f1380ee3c4a007c00f001a038a79bc16d03cd3c5e3748ee49e2712348e58e7306221a72762c4dd22ed186618886190ddd3a6e92a80369c6301cc02280a09c5b404c0ae4dd5808a4b1266dc19109aa336a6e4cdd51e1e3c5c0ec8dc89bab38b46ee81cf1ba938b60e881cd1e7538760888117227136fe03a8077255d277e91e89f3088a277a69ec481091d32ee0b58171197534d603a806d028d32fe5508441150932ee25d84a91b7d262e4c5843b132132de23583d699670a2c2d28e5f25112bce25c84af0c55006600c800d023d171e2e38af2837702fc2ab81ba99570af48d84c8982ea3b82626c47720a219e2600c1b70b0e092a5ebd06909fa428a390c2f90dd21efc760866f015e1c825cace3d17290a762dc829c972b3a040048a09138a280c5ca8a07062e0c2c4db857312f227545eb8a05057e3d0a5ebc2f1136e121c4ea82550602196c04789ef0dc21b9c7e18fbf0c0641e43d5815d0d1227e411681210be20a64787900908592e564bc848705e60c5c18589b716973f3c87287ce963b095438c476fa3ea0bb205cc0b90ede2fa205cc5b7017122b681c82ae8dd709e437584bc910701ec80a42ab9f260dc470040ff855603fa38fc04121211a5e26c8696801338f40044715803e006407146eb8126008c07146d5891a0ee482646bb84ce0bb22e8c55d0ba219da2dac1e903ce027c29940ff81fe165e2d5826685470bfc15142d5833e0b048a791aa848711dc20442118262090a059c5db217900260048a9918e6015c5f582f107c6329405b86ed0dae03c406b85c3175d002602b800901662f920dac54d22d102ce02b8a5b016e02cc2e18b7681670c1c8d680d7196d00262e180b3001206d4108808905aa29245d58b8f05e2329418384870dce3f0c7df815d238a35640909321173d0b561f180b30ae6)) (q (ReplayFast.packedGroup 6 0x71433186610e1e361c3258d948e1f348c6c890ed0e1e42ec2cf435f88ce0b7c33082e508da1d6c1af8901056a354c6d38531121a23742ff84271205369e3308da71c2618ec4b14e1388ce11b42ff85f5084e24b26d3c2e505be0ad4233866108da109c47149018eb60d7c22f846d1c26192c3248531081224041fd8da69c27198c3308d878c4a04e4313475b838a198c3308d1f09f61d6c6c18d870c4a189c209828f181e438c86e80549b0f192c6c3475b9a3e0714876870f0eb6429a6ddc0ad19150906332866306460902695c36700be44d267bc3230b511eee3dd90ea993714040f74c13838a0d7247ec63b0dc923d62838eed1e191e9e1dc8c9a883f0dcc86244078f1a4194032434785ca0b7c15980ad038a119c236816b03de136420388f509ce149c27e850108620d1c64f8d6d1a5633dc3d38d90868f36ec16f82e5056634cc69d82e905be0924330834719c2349c14c841f11fa304c2b98c0c868f422c387875b068e339247ecb89170617cc5c648f582d60b9416f82b3015a07bc26c84070cca198c7768e130979238e47e88e30be623d2709c32305ca0b7c15981c5181e384c2988f2b191a346c6748d5f1dfa356a795c46708da0c8c2188f2b19c2348c69584170532238a795c323181e119c23684311e5633dc8858cec9e570c8c330829511fa238c47a85f3193e36446c18efd80663fe2709c46708da0c8c21882e505be0acc33088dd120624346bac5ff1ada34ac14a8cf6981f303c64883651ae5303e1ad83711925101e332866308ce198427f862f246e12f2056ce131dfa02b4203850b1dda1e6e1b78d36880f0d8c69d435786c6357a056c1431dfa384c0ef81e5038a02b4233846d08623acc17282df05660d6477f83632226357c6918ced1b223c2414a841b0f36303c66884070ca502b60ef81431dfa384c02281c502d602b41ba8d3e82030dbc1ba8d74815b0d64039846708da10ac1ab84a109ce0c8c174847105ca0eec0a28101005202b4888836f1b0633ac68f8d5b199e106c3cd4f0d877235d2784c6370c8635b277fc36306de35ca77ec1e51a85384e0f28e131a8539ee0a18cee9c27384c0ef81c50f0a345c69984ef1cf6339477e8d53052e438c69d8d331aa618e40228eff1a6e1394780c381066d3bfe83b814119913bf63c28d331cf63394832866508e20bac233845f02d6421c69d83230a161ebc2d48eed070a137c69b8d3f0746351a709c1df03ca07140b5878d1a86345c6998efd1aa613bc7098d4f0cca3c043218d370a42435c3bb8d470a0a454c6a585911a7d3bf627786390a42147c86b84c51a8e34dc77691531a7e442c2c88d3b0a0e352a776c6650cc605ac19084e509793ace27684ef1a45387e26284c31afd385e038804503be0282702c3df0aa623826fec5570ab228321a3c069083e0d1a6fbc4fd0a6d308632490a0980715cc27847a987d6035c399473585ee1554470473389021b122e0c53b002e13fc29b44998dd21efc825915c820b0c3408244979d4a106424c844d0b821ea43b440679bd21924325863106b23c2439a8067092e1ccc0f183ed1e612c2e7768eff1bf91cce32583590e6a0fb46fb47018e02435224bc64b0e6a3d1c325873506b2125c3d78e1e892f192c78483710e66125c0f28de48e67192c3248f64892f18c43258de91e120fec0e2873304e6125c75947338c963b82033c1c506b20f646fb8e1703ca078c8b187af08262c2c1b48f991dfa308475b8733052a019c36f90ef22e52c2e1b48f2a8e6b3c243258f6b0e6a3d441ac836116161ebc7b74b0b9e1a078c79647359ed63c240e283591bd2005c324864b0e6a3c3402381e50672300c5858faf07f218c424b81431d79300e7b5864b0e6a3c341b08e048e6b192c7b5873506ee3d4239ac5bf0c96379224bc295058a1ccc39a8785092d1cd639a87330f521e146014f6f879201460288047028d3dae1ac83ec9e1b3c341b283771f3d3c3670083611bf9385e70b8f9f06d23e2a70fce1f1e953c2600b84ff06b214da77fc3711f1537de77f8df706d2380277fc37706e23e4a776c35b06ca37da70fc35b1e8d385e19e8361188938162df8f4a9bdb071c78e4deb851e1e148714de98c963d0a6e7c4fb2109371e7b7835b1ed531167c9835b1f3d30867b58f991dfa3adc795829504e60b12601c5c109323bfa5fecf6906e237a2211ceed07f63b8a210c04301410b266f383fb1bd9005e210864909a6192c33b852b084630e426c82c9002e2ff46338615183e0af45f793191806314a00bc4210c92134c325852b08460b2426c84d70a5a005a5fec43918e1005e33b8c39141a02248c980171bce0da41f68dea802f4af45f78a0d002e2da40ba80b51c2d108e61084230c96192429584d909a60b242108bfd0cee281c1f28dc69843108c32586490a56136426982c908422ff433b8a07087e10e44fa89ff263218544e582bd13b53046796835b1e55108e32586490a56136426982c908422ff41f486770012108c307860d184210e46228c1126320af45f04c218c9614ac6e344238c9614ac26c84d3084219241648bfd07d200242118dc70cee10fc21c8c5b18da4c6430a8bf5057a3082211c64b0c9214ac26c84d3059210845fe83e90846371e1f68f768847192c324852b09b2134c21082c917fa0fa42118c8987da3b52211c64b0c92) (q (ReplayFast.packedGroup 6 0x45d2002cd370746351c00280ad121e34dc1d28cac87470e8c002c0050d5512566af82df05ca13fc2818d91092e348a002c3471a86001429f84951ae623d46be44958a7e34fc28e86ab092a1e9a28ec6ab064614fc69f80fd06ae1994331816b0a3a139c25e84e30a9d15ee31e86431ad1153e28880831d5e00cc6958dae8a3b14440418eaf01fa13041ab854f200a1e3c695851c8a9f0c8c332866302d6352c2838ea9097a138c6a7453f9a7e03f4260851106ae163427485b30d5634dc6458d331d5e00cc29f851d200a1e4c85d857b0e92167c6a780ad02d6138c8a1854e8a7f13a42c6853f09820d5c056878f0f32147480681d91a36443c81646ab800a34ea2d9c0051a76125605684948a9f1f046624495870a38c2203c2e905be406c81642c590ae345a002cd3701fa0e8c0028d3e81fb351c049c6650cbe1252002c357015a001435a84ed058a450c07e86310126417483b878d20ca019465e840719b2405c8438cc4880f13b43644093858a138c33180ad22861ad42768005067a0d5c332846708da05ac6678d5b012610a467580690832019470c88590eb2347c25e86e30a1a441c14c8d8281270b1427180ad228605ac1ab8093000a333c0a1833d072a324402f913b0d8e419442990a71b050b1635a84ed000a024c19e8357015a198c22f865f0cc211b40b584091c3e101c4808d7f0a3e1e343c890650e6e0194675854f07fe333c0a08395192218cc853805504d2360c2098d5b10a60b1425090c88a9f35fc236845f08120d5c05682e515c60e540a08ccf0dba356a203c6b5000a0d7427683570a9e0fec1fe8d69193a335c321814120ba101c679454f8d6a387c236845f081213b40028093067a0d5c056865f05ca2b8c42a8af7072a01143ae81410516066456484df0a9e35a480c8cd68a9f13b418d877f0c7a16cc3c690770d56153c66a475d89da0cf4233846d08522bc420c8ce90c86409470d46b5800a024c19e8357015a119c22f846d1af21ad42048d9d07f62b8c1ca875d028210a4677841915e11d766b18d9d05ca334c36ec28b04ea2b2235ac0931af2001419e8357015a450c07e937719a60ff457186b5072903f62718774800b024c75780ad01fa450c69b8cc906ae02b4049804501fa450c27187751df609a435a87490e9641943a786dd225e001489f46b58c6235e466983fd028633bc20c8ea5092200f2266c4170f5a495a07ec09306ae03f46bc8d9d1cf6358c32084cd083200f40a28cd281fb353c07e86b506ae13b431e875d10af073c699475d9a3e0fec75246b581fa050c223cce1039e33a2097c41720461ad207ec46d08be102409780930ca603f46a9412f89da0d5c0569017025e0194672412f815a14348ec828f08da0cf42339017085217c431e83d906ae19843ab8759200a1b8c7fe844700d234dc1fd875d000604ba223c0ad202e3392097c419188e111c581812e90a74194332866310a612f428690871a3d18ce5768ae30b7a2b1a24bc2b5039a418a1b3cd250be20b7c1728d63056a073414b8adc81270fb426c849701261dd407ec46d08be1024233833d0be2109c69b83671a9d024e233833d08da17c421384d9015a1994331845f02d6149425e8093004600547f380fd1a6e105c48983fd07f633248a18d4e892f0fb431984d906ae02b4332866308be05ac6218525097a024c01180151fce03f469b82690c62020c6a98649092e405c6a786db10ad125e6a78ce5099a0fec24b4c4389b202b48908d52981f07348764775815a198c32f914326ee1792319c0ad19160e3c6ea8467067a02b426c8df71b790d9e1fd8633082e310a1abc35906ce0d5c8158c0e86af0d9c056804506ae3f9c4428da71dfe362a1abc77500da119c00e83670cca11c4331816b1b4e0d5c6c584d91b7612f21abc77500de0d9c67680711a4601b465c8269015a0b7c1728eb306ae073c14a82b3130a286406b905b0a262b726d3c3631b4d0d5e1b383569b4f1dd4036846706ce11c46d38d431b7713f41eb4da78eea0074332866302d63bb425e84d906b635e23bac0ad008a0d64050436786b202b41b38e310ee923761a388dc86cf0d9c1a3835906f623768158d788eeb0d9c1ac902b19210d9e1b7834706b202b41b88e31192d0d1e0b584d9048102b6056834703c20d9c6d3850f1dda1dd41b78371192d1dd6648837b1af10d9e1b38d3b11ba1dd46dd834703c207140b587c109be138c6a18dcf1a8e34ac69f4dcf806636be6998d4f0c7e148487f878e9a5716341dc8d4a91bb34dc1b3834702d623723bac3471a56369c2878eed0ee9369e1b38d3a91bb139446e4d2b9a56137c6a34d2b86ce0d1c0b588dd9a761f063328663064646b23bac3a31a6d0d9e056836719151b2620b906686cf0d1c0f08d43038a13b41b386c909ca34cc695864321ae199432f855f1a8d1b263ba8d371a9e1314019805f038a198c32f84e3083e1f043648631200a17941fc88dc9827198c330850d056218ba3bac36709da017c0e28c130eea356a6c3c6630cc214343124c958cc619846d7490386ea3252480c63d1afd2376262837321d51d6e36390bb20ca1e4c6e78521082618c43144347815a0d1c0f7475580ba1d546694347868e149c387c2df062e0d7e32f86610d4d0d1e0b584d9048236ec6998347015a19943318eed097a0d7c6b98033181e) (ReplayFast.packedGroup 6 0x1de43bd86e909f20db4266843503fe00dc7ea914690ab06042b585d3104b085c1ec88548ba70eb44b4451d88fe120442444cd86460c9444a857f103106062668323064214742b584cd042e0d1c412848110ae1de47df85d323fa0c0c0c04857842e1fb4247485386460c8428e45d39f7e3f0c10b834706460c94190848102be47f406683cf091a147448644cd8ad6085c0be834710a60c8c1908393042e05f41918327028632dc1d685d310ae20443ee84cd1015174e10b817d12ae254441b84cd8ba60c1c2664857842e0fac42a821707d605f44b486a51ea1215623f84f1091e0b2c183877b222e1f72429c90d120a209418383df09e1133626684f08a3b14741c945b38b66200a28ec4af094e0c8c190851d07210f361ec83cc908711f47024831875a22f21e6c48d06460074192802320d60f323f6c7ed10060f9c48247ed87d60f943f643db87be0f6a3ffc7630ef91fde405836d11211eb678b877a8f530eb44ae4703875a210a28bc15d21d21b82272c25b0f59085e2728b950972129c25784b5126e145c4a28217115e1a844a5830510624cfc3ff4217842e252c38182172016252a10bc21709ca2e5210bc4e5119612d425784a70972085c42e87a9127a0b0c49b853523a5085e27288cb05e21ea410b81651061085e49e830b119623ac10b88308e071a8438144e584d213923d6c5d505150a8e12a82bf0bee0a8a3d4c6a50e051e9e19083270f3311dc20543a99f260ea471d477584b60c24159476b87d6123a3aec5f108591d6e1f0848e8dcb07940cc46b58bda195a2d9c83701ae22d22d4c84901ae2302267c5530ab2222221ac30b20dd0de61858fe8868f0d1c1b083791ed60c847a2434786b20fb41bc8347099e0d6425784a706460c843728f811ed214dc29990fd03ca078c3258f870d6a3ca47c48273052e16cc1f288cb0b5223aa1bcc34706de0d6c2678359095e0c8c1908327028605147a490fd081e32dc21a4347899e0d6400e801501421d6c3ae81c5099e0c8c19087751f160dbc0a181451f423ae474781e503c60ff49228c11068e09c41bc8295088a1daa3bac1c506460c841ad83631f2a050c0a281e31d6e3a346c48c108ebb0c8c1908dc68eb710e421e8413086a24f42e98703875a25121a3c3230642245c1a389268dcb0c8c19086e51f060dd47c046e586c60d847c6423b862208ea35ac323064242b476a44f98dc2236a267c32106461ad43aa8359096a12bc253836506e214cc29b863117fa2c2c03390fd1f123e1c26786dd086a174c2af86e51f09133e2d081c506e20d941918321087210fc27c8f2903c23bcc01884cf21aa09cc381475586ca0dec1b88f828e93122c23a474786b60d8c6fa45d38ba6090a372c4b5095e129c25c89370aa62512121c321064e090a35ac3230d6a0d6c6ec4435a17e249c21a89168dbb0c8c1938e9c8d9304fc20746b58642375a355c36f1bf518f624082ff1c5916ce46788f10b5345dc7d2435786ae36c22cfc25b23b5163618187a88a331d1c84943ad8a2e0eb428c877b0dd21efc76083a92125146628c848f09021f749318836875b146428b858d1006353405b83ac8b1f14c404f8394875b1bb437487630ef6123c22983ac8b1b0be470290d30aa6114c3a3451d813e14d228cc4950a2f12d425784a709721ffc931893689cb1ffc02b88ca899b1394266892889cb10cc48d84cd87d61fda24ac3df07c2200a1d1d3391d810d5e7f29092869715042a2824c81cb1284533408b81ca022a035c05b006201aa1a3c3f126f246ca175c5e1248508be32384db0ce2428207ec0fd1446144c51240fd8a2e146454d40ad9e9a075479c40938a8208bc2af4053807e0cb2002c0fd1a7e001481580050b1e014c05691431dda0d5c1c5838906fa0bac04983a285d700141c480530c620d7c2cf4053800a14741be834705d634cc0568005110a163c8a180fd1dda1394029835706960cea223c611084d0d2e134865f0cc20b941fc85db06962c1458891cb161d0d2e0ec81cf1902324c64384cd0a1a327a1a3c2eb1a6602b4002888500a60d5c23382df08be0b94236838b1c2e38c4050911319f601bc57591b30566111c6168bff02522992175c0ad000a2214029835708ce117c23682eb07160d2c050911319f601bc8d9835f185a365420c8cf885d734cc0568005110a09a477684e506420d5c332847105d6119c22f816b0b1a12541a387c10b52325c69286e51b3d12566498d8b071212522c6c005228234cc0568005110a163c8a18eed04d20d5c1fc851d0712334c64b84cd1b3e143469281cd0ea90e8e3308ccd1aca358c6468d5f1e1214142868d671a36163474181d10745167e3218da08b1f00148a080ad000a221417290bc8a9f363420b8f588a7f34ec20b8d5286970014194838111b903f61a580fc87471b1c6f5875a86970d2c64580ad000a392c2a682e9044e0f641d1853f000a3bb42388467079e161c036862c87470e8c29fc005092f0e048154367885218a21a5c08307b202b4002888504d23bb4815834b0b1e0d9c1cb8507092d0d9e27e84ff0a0636946b388fd1a4d0d2e00283d9015a40ac1a58eed09ca0c840b58367068e13f41d143678106199423882eb08ce117c1cb87c10b520d9c6cf434b81060f640028eed0a2214741a583968a3b40ac00244978b26163c6cd43a387b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e82257c1d50396346a253cd8f04e6357a191d161067109066a183230cbe198c6ab84af096a117c236870f0482135c2048d4f0656322c69b83fb06e22f22120c6630cca129c12084b10a6d090600a86630cca129c325865f095e12d4233846d048212f42138503065614fc36d8aca894f005479b84a6895f005400286650cc60b9414490610c9a12bc25e850303ce14ea257c4b10a710cae0028d331a0609cc6a743239a86355c002866305be197c1728143028a0a1c19580411c0e0acc19184af097212d63268e36895f11b4233842b000a0b941438d3305be0b941598ce51aa60a6420d8bc08657001417282870cca0ba422f865f08da088c257820f07aa102c25a84d509722c94593832b1afe0ffc66744b9800a12e225ac65f0cca12bc25a44b9897234146878275198112d632f8663000a0b94143846d08be102c2f684b510ba12e45928b31165a0cac2a98d7a897341b41398277199912d600a86650cc6119c32f846d10f62d345a884bd0482154c27f84290a9e2d22257c4d30ac1083e0028d03195a083c6a344a78a4e44ca24ac0051a2209c466c43238c960c8a1ebc05f06ca39fa1d6c37b12050c9e22f846d0a450c9639b82c68647198c3309372842f12843124181802a089c11280a52041021e00a830f03fe096c7e692ab029646641a680291b7e021a097c30d21cd009e00a842f006d008e2d286ee803b096c82b4015842e009c24a87dd025e007400a80230186060407186911a3a20420c0c217004e1254401812f03020c8c192909b07ae1f94246830318062042013c12f042e009c0be8327061607fc2e186a510160fac2e94327842e009c0be851d030212d425784a7064612e437585a9116a0fac1d688bd091e1a9404787790ef639bc4518fbf0dd2479437083268b53085c24a8217004e05f42d48837060614742d986c48b53085c28e83eb0b520f3442445a9842e0c0c06b815f1f861de43b54027842e009c097894d107a0fac2d489631a3a0c1c60188b88b53009c3f087a889f3095481d43279132236c190c47f1f9d009e318812f0302009c2f8832120820c9c35c86dd09f10c9e25784a70c6214d48214321804e17c40c084b5095e129c191832509721bac1908327118217cc8f588a6864f085c25784b50972129c37583270b6616a4346c3eb079b0c1460143278c763962190c181061a43ea013c631096a12bc253801d09721fdc01390150dd60c841848317064e1a8438180d710623992193c321042e147425784b50972129c375818106460c941e883d707b2122424786250ef23efc73285b31f9e16a2013c7f70c6204bc0c0830b213607fc06683270d720c5c1e690410d4e197c0138d5105d9009e01380150972099c8488fd4879b18c410b84af0972189c57986a10d1a0f343818fe1024248da193c181025e426c06681ff061618c425784a7003a14d40e08317102a0c9c33086a1055e202c6a087f2864f405c257832309720c9c65b8624902b12bc25386310a6a410440a881d106e40c44ab481d8a2a3d5240ac86b206220523fbc181025e0de419087f7095e12d425c84a7030204bc1bc86eb0c620c8c192881d103120c60c084af06460c9425c881d903a47ac312481d83020c8c192868d07ad2066733887f1ec10c8610b8181106222d440e83eb16060c8446047f7825e060425a84af094e12e41bc86eb0fee1fb473247f7895e12d425c84a7030204bc1bc86eb042e20c445a881d07d63d9c7328b030d4216a23f6cf1b04663d7a3ebc47f0eb51b46350904c8adb1a9467344cf9dae37740e98f3a8487120412143478902489a12cc6d110ae071c12c412f868e04bc1ec8217099e15b23d3c3050fad15b63d3856d0fba0c0c3f244cf899e1f860c083208f4f15b43f288111806200a2b6c56d112a16a43dc456d88fe123c3bc877b1f7e1ba41b688891f9e21ba1a3c12f0616170c26786a10d4a0f6410b83470f4e123a1a3c2170ef21dec37488550fc20db47df83470ada20623f0cee50fc1133e097821707b2133c3f6877b091e120438147ed8dd21efc84987f68ba71c0c2e983a98902154480e4347912a22348c2887486431a848f9412f842e04bc3f683211e9e12d42538562864304bc1a388770aae2412097c32106460e4425a84a70ac6219c1ac832306420e4c7238ed510a618c41d484cf11223e747c7864d0c9613447ad812f1eb10ea64338853096a129c2b186a5002a0c840118fab01920ea2448c4b5094e158c44848af816e389a448c4cf1f55219e24a821690bb001468483fb1a1d133617484cc89f313e447189630bfe24b242ccf151da9215e78781cb1e75215677288948d0311fc3404825860213c2405c3ad12a1133e26789510aae22423f9c3ad10cd1a460ff8313096a129c1138e9f0abd13e647185f50bee24d2266c00504490dae1b5921e877b040c8e64243a44a3b920c0c18107b2085c2b583bd099a13e43d3848f0ef21dec7df86e90d220b2c178868711b624942f082428f4f147410b469182a2329408187a70fe513e61d683d90ba611fc278848f0596202c88b877a899b39a426641bb85ea06ea266c21702fa0c8c19387a91c7a1a2c3488427075a10ec49843bd842e0ef40be84cd08821ea2266ce69077b085c0c083d90ad612d4257801d002a008c2c583bd077e215432f8825109220440618481091e) (ReplayFast.packedGroup 6 0x133c37b81c08b671d1c6f844cf85ca134c0a2903c83af133c26681d503ad13366e081d91d9d0b96185820f0a9a00ac7e58fdd00920052107c2e50cbe19940028289041e477c266420f818e0b9400282890b620a1c332865f0cc20c2c18b86a71f8a4b5c2ec820f0b660014332866303d215bc0d780648b67040c32f85b3028a3aba2d9d2a3156116a60f48259109516460ef91d88b074bfc1e881210ad632c22bdc1010d31153e30e861700c914fe24091e08a730d2465b43ab8ffe0eaa291c48b0d29147e2c1857d00c9087610e82ec8a3b0a6414a8f1a8a0f3ac414b8ea689f3123482944f5813a026401444e7a1c242ba263c5e90ba2401c2ad8064820314148038541020112fe2a0850700c9022e02c802d0115043e6d8810f1d8112f62d286470c5512e6246839f0afa0f4a00ac0151a41129e00a9188892b005492e4471802a3872233c0151899113600a85c681df00540774283802a0a0a0d6c015035910be00a91ae884300543054407802a44e21d6c0150f6d0d9e00a926c86bb005430f433f802a4862193c01519bd0b7e00a842e8073005401c42c5802a184a120c01520e9046600a811883d7005491541a9802a423a0d3c0152101060e00a90508203005433d4065802a12f2014c015005101563538008807f011c780403b808a1b92000c001007e04041208511038a3abc03880470141000601f810102da00043e084e1058a09042bd800505ca0a24288803b0ca62f4425c846d1ae2119c09f842a8077090401f810102da00043e084e10af60014172828909ba35c416284670cbe1984236803b17a62f445ea861520124afc52a8b251ad6014e3de8772807705b43e084e10655000600a803f058a04040b682410a22001433284710cc6119c22f846d00a6000468584ed0076060c13481a70a1a12f43bb84bf097242a43c6906500ca015466e81411909069e2368471000a119c22f8d0b0076198c32f8427185a194c27085ed07f206a42264183820200042368471000a119c22f8d0b00760904029803f058a144417281830be2109c6168bcb2466194a0c1c015020200042368471000a119c22f8d0b0076090402982c502da19943318d110a1a12f425f833e807700142098417083234446098cdc80030054120810100a600fc162816d000a199433184670cc20b9423684c7000213847e484bd050e139c286851f084e1e3c81481a7158e2f545e58183036600ec5de85ff19b1069e00a8241098e040402982c50cc619940b6803f0002138425e8fc90a1a069c0f58417067d07ae6af827119a1069e24a8d6c8003005412084c70202014c01f82c502da067428880050cca198c233866105ca11b4144800109ba12f4273850d0a3e109c329878d185a2bac61f8bd120ca120c0d984a700ca2ffc20b830109f1000600282e505120904263810100a60b1428881a71aca36346d184ed215209cc3c7878d17a240a48328653030601940008cf1068a104c60941a78482131c0808053058a069c25384b909da42a43c6879320ca42ec03281eb027e33a20f5c2730d9a33cc0a08c9c834f00141728289058a069c2668b24834f0b1432f8bd30aaa2f3a01fc2c5020209046ab82df064e131c029803f1ab635cc0ea84ed21521e3c3c687932052419485d905f00ca1b346678ceb0282324201fc03f1a65014e33184670cc211b43188fbd1e1100fe263866308ce1984236864303aa3fec1b383ad06ba363c0f5803f098e198c32f90052052014c0d3818307f209a42f684db1b1a155c2ac8c38875b131c33184670cbe11b46498c9d1df242a4134878f200a40a402981a707f217b42b484db0c8e32642138c9f0ab2105c61741eb8f1e07ac6c886471f790d9e0ea86bd028a3322193c0051a050b7e0028d031a6600540808d710a1e0b140b682410a220014332846705be197c330846d0c86075419381f1200640b45768aef15d6185450d86531ad617242e387bd158e3fb45714327848207540808d71058a355c1938d4f0cbe1984353864708da119c27a4327800a117c172846d0b6209cc7fd828908122f241ff8145199d0b166ab824102020d8c69d83751a7e00141748d710a1e144416f8407203618d416f865f0cc20b948a286a68203090408082c507da0eb2162c2410a22001408081ed058a0b9419382410a22001408081ed0cc20b1457782e505be355c1b38aeb0c8e0ad456b83010b62108457444af8aaa351a210c66115de197c576824115ce10843b8866915561534266442188fe1ef43e38fbf0eca1a1c2c8848e86cf09043218d3286470c8c2578d04864700140ea81cf19f904061208d5706460402193c28906562b1a191c04705be0b940a182b3000a14440f482c508ce11b41938367064610a403980a086470b9402382df0566198c22f866108da18bc2508322864f144400282e51e120c9c144865306562b42080c2df05ca355c12081430566001428881e9058a04041b3879b08410d9e233866108da191c64a83668843198457782df05ca0acc56b846708da10ac6ba8ae482030b7c172824102860acc002851103d20b1422f865f08da0a24204810115ae18cc6b48d29052a33ca080c005048214440f482c505d20b7c77f810100e627841dc8223049210841ec800505ca0a2432f866109722b3c56a8ad3154e147455a4327808e3f24193451d8ae6)) (q (ReplayFast.packedGroup 6 0x189c2f38f6302da3c6414b8f3e819307d43a292ca8043006c3338053006e0c241868817004220b42b785110a6220cc411802587ca15548de40219042211425884a90976189c41c85e70bea3d8a00dc03700360c2c40d8817103e07d4177830910420bec12a830d108a196c75687d8803700dc1858309061a05b400d816b0042009446b889311f622fc06088691e6e038c40680d71c9a395c72c82951c9209c40a08e42818305b40b5819f02ea3afa012c0370616006c01080e306120c3417d84b1097600940608627062a058406480d5032a12bc40240d584aa196c37a86fb0e321f5444591851101032698687e88183009401b830b003600840718309002603040b080c910e603543f441618026008406088710fce035606b934c8193196c01b82fb04aa032437a819510121f7c04782330fdd032601b830905f6032438c808f0425009601b830b0042004c012886d1176225c3f180d5011e228408f80c1016a125206ac3090616226c18684b10976189c25788b6819323dc4478b1d11a5014e01b830b06120c3417d80c900a6223c4b288d3107e23dc45d81f50cb60bbc12a86b30dea0654404405382c200dc1858309061a0bec32c805301aa235c44988fb117e0bcc0fa82550d661bd429f880c81ab0b5c01b830b0026008413c886d0fc6030406a427980a60b5c01b830b02da0b948fe82790ad62062172c0530faa1bec0ca87e70faa1bec0ca8659006e0c243f487d50df606543e7803705f6095438c87de80a7196401b830b06120bec40b881f1042206c17b825503ea180c02942d7862a00da0d1c2f70cb223ec4a988bf04aa1dc40fa87b482c3032401b830b06120c3417d8881128e239c45588c7128207d412a82f30cb6180c373836d0ff503260b0803706160c2418682fb011e0324440894711ce22ac4638233122903260b08013004200dc0648025011e047c1858309061a0bec10981a311ae23ec45f892105de09540fa8155017e04343738ca30c05068e0128013023e11fc0d1881f112e2fe43f341a385de196c16b88a10346237a16bc10d017e382a119c25505de196c0fa86030dce1b82109c03706160c344498871102e21b443d86e10dce3f0c0ca87de82c300dc1858309061a0bec25884a902da05ac0b0889310e2222c439886d110211fc65585b5109505862d882e5006e058418a867682c30b9425d8037061a0c24258862706160bec2a6816111a2257c47988b705de196c0d1c25503ea068a0b0c5b106160c24186832302c219e423b821308fe08cc22088c484670bbc2dc88a10656237a109c8d70b7224820b0c30d06120c2c19182fb096e12c40b686930426235c47d8845117e0bbc12a82bf090207d47a08f0f1e7a34c416b8233053e1bec0b042138cb611fc25a88ed1186226c7e782ef03ea084c3e744b58bea46143e98723095e05b444b88cd03ea1fb46ef44af8bea0afc7a04323928e20b447388ab095e231a172c03705ca159c186830906160bec25d84b10c4e12d432c82f70ab23d6430f88d111e622dc12a81f50645187e2db88d70bea230a25ac96512b2234c41f88f7117612be1778487065707d420e43238c06455a01bc61f006e197c25b84a9062e158419583230ade16a42578864865712dc254865f0ac212ec25a86250cbe0cac1938d468c4b0cac438461f82e205ac30f8625062e19341444625806e197c0b8816b050e046c65d461f806e197c191856f10ca05c40b592a9051112be257885e864705b40b583231a8516a60b6816b0b5100de0b7801b02e20bb401b801300420302309cedd1e3207246f0460b9d9e073475f45f7866e102a267c3b9085912560868e0a869b04e4208432791a6155446642e5911621c42db888e85c7188482042df8c3a148a140c09b030e079a107c5e11ddd063e5028a090bea2752043cdfd134a154c4d44015802a4664107830b255607fc171834d064e0c5c140828b050e06148b382df1cc20b940b58087213e35444e98e5f037a1624171818f14522b8458090790bee1bd45888d550d4a2c4a0dec46908de109a0c7d09f08d211bc0c78a190bfe109c50f418f8ad611a42378cb105a2048421881bd19ea063c56f41bd95fe063e2e68282802b083c18581ff1fba3f2c0c781bd00290a9617c84811c0906f618583170502063c110828d0ce207fc8e784db041e3f2c24a8247099e4aac19393130c1617941bc819d0b6215341298fcd0abe1a9c255854322ca40f487e80cd015e410491f85f125e604849a783d91fc206f454e897f14de184c396877b054a123c165845322fe054a309c6e90ec232941d782cb08a60a946b087650e61182e26d830b062e19c4326855f207a12ac8b244cf844241241464247849a00e41234495831e0a041858317092a133c11092f6899f0c2c0c7820f1f9a3f2c0ff822519c6012c2674495831e0c2c1078fcb1fba07fc24a8015844a06440258014899f424437b8e5c892b0a040c78221051a16c42a680af00ae06f4503418f841e3f341858fcb03fe3f54111818f099e125406f8e5c8bd3400c1bc45d381e617263c1848e8b8f015c4f144cf83fe088c185820f1fb6137c8e78fdd0506426c03b8378850307fc107830b050249f48cc82ec85cb01e403f824685030c2c0ff82e5044a083c14082ed02963fca172c20f0a9a00ac7e6830b03fe0b9425090c3048e) (ReplayFast.packedGroup 6 0x10fc1a4890a81cf150c18d87e10f361e8434f80e71b261e3436a83e11b31039e2a184810db61dec24782cf0fc21e6c3d0869f0f1a0fac07382ff04790b3e2a187e10f361e8434f8481063e0c7416784570db61bf43bd848f0f1a14fc1f587a88f431f7c3d085428fc3023c3f087df06e625823f0c5430c621e6c23b854308761f7c3a389328fb347f43d58e331ab215ac3ec47df8a860c7c18e847f24621dec6b087d710011f7618086868fb3033409085f10e390cae2be832a8f97110449147c18a861fc4220880689f30c3424684f90842159c34c47bb87be150a11ec23d11dd1d0e308860700c91cfe1f887ea8e6b0c7c18e87348a871ff418e831f0e7e252432d85430e861b9c02b85771191150e39f8949090e20ba234c5d50ca10f061e0846886e7123419142fd8cc20dcc17e84750a86401a39fc7bb12861a8439f429d84aa0afc14e47bb8f7624ec351873e8f771ff402b90b111911c7610c902e8d0f0d2434386850ad617c438e47a38f46209a3dbc355196d0eae18c831d07be0eac6b047b5925e10ec4ad47a9a01622ca3d1c44110751e86499843312451e6e3cd892b088224423cdc43b086624723c6c7f508661fc23c1c8290866209a3bbc3c308611d8613c892e864711dc1914747891a0c8a39fc0090ff91cde06b8cc68e6b1e8c6d847318836356228cc83506320c741f185188e5b0c7c18e84570dfa057238ed11f269d1c661f88621215d1c3e270922e8e0704848dd45838c4210b2073c31f063a115c37e86f102be039c0a945198aa614622acc3490b05134626883710ab11c0602b8a068df33dec70181cd1e65030605b80c123c11bae3eb86e5a00215da36ec18526891b6e18e831f0e7d16f62cd87cb23f902e605c8be7189616f463a46cd838e422a362c47f09022a1a35ec48f08fe12045518441150d1a566f281cd1e39171e2e38bcc8d270fac91340ed8a8203b2348c4ff0c9614ca14bc4db0a86019200dc01b052d0c8e00d8322864f006c193432b80360caa27ac01b09e912fe00d84be8a3f006c28f454f8036153a080c01b0201131e00d84c68303006c0c04471803611c2233c01b08cd113600d844c88d3006c67b40ef803603ba141c01b050506b600d81ac885f006c217442180361082203c01b080d0d7600d835c85fb006c17e42c580360b1208cc01b023107ae00d81ea8307006c0c1406580360192014c01b00510dce16e84690d350dae90f836b1f4e0dcc700467b8c960582334c1c71e6518ce7bd8f2703963bc21d1c3a3091d18961f587348c3f048468a46099f863efc71991d11ab117e60c492be8bcf0fc424485b986a6111a2d4c1bf14f10ab680191a6854f4724905869481bb0ab415382ec8147018405180dc8af7169c15b44f78ce213da035c06b03a61c022b7c60904c60ada2b3c0171845158632880670cad156601987ba8aab00cc1b890c68a3b03e414c812c815b02b476a419b8916066a232c6151a5d091e18782e104c6091a0b7c46502dd0876002821c8a0f0d943a3419b8272066a273c52f24d112ee0028ec6896f0c247d244b589aa3082174c2db05d100ee26c803a8803071420042fd8cbe4c0216ac2fd05a912c62098fd2895f12242fc442f891210ba254c2d922c9031626986f88027004c062449585ee4b021b3c4d319b50ba617483668657122c2a78698864f122c191c30d052d0b9613185ae85af0f9c1f58ae8853f0fc429c42978d4215ec3684279861a1a8c12742338cbe0bb2109c31305d9068e2f5867c82e302dc064401b8e3a006a0b7c46b0782109a0b6c47f244d05ae1b6847f0dd21dec6b0416389022fe20b0c34909cd006e0b7816b0446006a064c53f0183035c7eb40378f564bf48fe402188fe1a1a00dc01b006e05c40b58289050e04fc2ea85b1004205b406086490ade09649528864806f008400d803706120c3425884bb02e205ac313816302da030606080c90a0e3aaa064c29f0a3a3c3a060cf410a3a3ac2010c01b006e0c240b8816b0042214414381451e6d00860b6817102d6008414482590c9a05b40b58ee11bda3d0a010c021061223cc25d830d0962189c0b580539dbe009631d8ece80430c244798021038e0c547a1402189760c3418484b10c4e05b478d863b1e1d006e01b8309095212ec0b580530036199c01080250bce030443988c310a205d476e40c1804200dc185830d0192235c0608892819312a425d801b0cce00942f38037061a0c2425886270042014c185816b019221b444b88b7109a05d42fa8f0a819312a425d86670bce0324409884b10c6213c24382f7065503260b6819f1e31009601b830b061a009444980c910d900960128021006e0c2c186816111ae030645f80c110d1058600d82f7004a008402980370616032444b884d04aa05d415e8feb1d450326012801b00a600dc185830d05f612dc258858b019100960108053006e0c240b6816b10e6230c42881751dc23b743268258804300dc184830b004a226c18688fb10e6008400d80531d461ef47e181950fd1035617b855507ca2382012c01b0cce014c01b830b06120c3417d84b7096203542c5856f0a2214c40b080c910da22ac45880251139058646b81a31125032625b84a90cce15840b080c9119a0c9c7ab40c984aa03220b0c5a9110e15cc7b0864d1eb9032617986590191035625884a90976))) (q (q (ReplayFast.packedGroup 6 0x123c3bc84970f820c243dd401b847e402c00e82df061a1d8407880cf08ee006a067ca8d0902123c3bc8fc30a7e2e8c2208b92803b08fc2e182df047e03c41d592070ec2125c30680c109362e9c1478309091e1de400e80ce89371d8405b80c1174e2e0c581863d0dd60a6437e8e390ada175411092d4875708fc07885d10f5108fe07882df0d421a9439683ab16aa02d462e8b5500ae2f7411f8c5f18c61e34544816515f214540ba82c31e763b3c7748e22847f317c60582bf0c52302c11f8f4087571cb407882df0d4a1a84307830907560fac5ab8c6915160bd41b686e7016210845d043aba40e489c2478b5d09360eac51a460f8f060c2c3078b5718d2303454582f51c6a0db2307d20707d6489c3078b5d160628d23c1c49b06da1b9c3e084968e5b03c435082df062a1e0c0ff80150e5a2f745448c630faf15443e5c6e70aed1cb600a86a50d421cb49038761091e1de43bd86e90f9602c43758a588f9715dc5f1472da40e1d84396848e8f070c5407886a50d421eec16f40cf8ef21dec7e186e90f0614fc06980cf114a2e9c5ba8e3324061c0e07c812d02121c0a3e0cfc31f7e14fc5d18ba7230a2e0a3ddc78d240e1d8424b848f0ef21dec7e18fbf0dd214fc2bb8ba3174e2dd48c2801d17051cb63bc877b1f7e1ba42bb872d17c51ed699d91b905191ece0c28fd5045219c493547a9861a0c7a3d1c4fd03dd1e862b584628f370fac1f38c2a8f1b318c62e8b9f26be2a223c1c53f0f562e9a3b0c3e307c2317200dc48d00350b1616286508e8306dc1d6473588822d22396cbdf230a2f0224bc49715211c463b18557075d1c0e371800a8dfb2dd41e68be28d9b15742ad80648d5b08048fc466d81621b9a307c6cd16b9115e15785ab24ed08ee2ab859881e3115c63082df01e208ec547460585e2054a291c53f1f861de4240875a81e3115c63082df18ce0fac547858d174a005468e8be118da02dc2bb86ed0dae454407845198ca2170432b44578c0a0b7c22b926318b9115e30782df0a460f8416f845709021ab4545445788ae123c3bd82f90a32489c37487bf0cda11047ec887d1b6216c4594810323aa2cdc17f863d0246049c08787328a470b7c1f085710a461dec69e460f85be183c0048c5d0d46318c9a382d11511183e16f83e10ea2481c30746db891e3ffc3b9460f8c1e123a36ac60f0fad1b365ac85f5166d1ade1f392268d5b422451a46a9a1d20db2331c1d91ba507b60c281ed0c9a0a32307cbfb0ef5181616f860518ba18365d083e102e22a2a302d26305bd180626c88e88147198c81a4007800e028a087c007021d002e003800a8b97001c35445bd800e43da2b7c0070d6d150e00386ac8a47498c545451996b24224632449d85e6381224dc49b07d62d5a24dcb5d16360f345ab423b8902319c3498b5a82b706ac11d80cd02b5125e523868d1515115e51a862515151086183865b032a035c0fa90310be208d21d5c0b10ef10e9e28a85bc87473efc996431f891a0c7a16fc2df12ed0c7e34c860508410b7e16f830d1d3e0c7c24089f8863f27e44ff82f91c0a27ea16fca0105be26d44fd92010faa1d942438d6113f10c7690087cf06371efc8d443198c06094c82b42fd84b63554080426d84b609b216fc9f91402121c4fd82d3059e2682169c3df1a390b3e3d68d60847b0b6c82b41018dea1f3c6ac8e330be2048438440e78dce1de43de83a2800f0404003884101ce150c11e8279011e1e0a11ec101000e2104073854310761e8c21d8477064e20a2080c0070a321f6a073c0070fbe211a003c54309020c7c18e8101000e196417c84570e821b6c37887c70ef64574247904b1232150c1f587f0800f040407380070a86247c22084330ec2256a080c0e7000e150c24081010cb20b4c167892f07e2122c16f895b088a242411e870302b908f60038543090208f216fc0070ec2039a167c1010cb2001c2a18481059e08f67e1877904790b3e0808659000e150c21c890908261ed416980e709020c640ae90790242106c47c83110c1e15bc6c0832f01dd0406003831d063e150c24087410f8e0b3c08085b122ba1b6c3bd823c859f150c240831d063e115c378800702061cd4901811b11a904062a18481063a0c7c22b86fd01ce001c207810105960bc417c872d11aa04848ea88f920f224bc1f8848b028e4c5c24b84288203150c240831d063e1b6c3bd87410f8e001c0809093047b35844a741018a86120418e831f08ae1bc40a986db0ef60e9c24740e7800e150c24087df063e0c744b3865905f2115c3a086db0de21f1c3bd83a2800f039c00383f108ee08f4167848b063648d433c85cb0202148c16f82fc8203040425f8426863711dc80342cf800e08f423b85430902401c3ef85430a9a0eac4aa423d81ce001c11e84770a86120419387df0a8625543dd848f0ef61ba4652880e847b11dc3ef82f10d42083c46c4007800e1a94350823c800f001c18d8f4a800f150c24080070db61dec167848e849f138433b40078636364c0738543000e093c48e843f0692241a127c31b1b26150c2228441069223fa11ec7df0a861f2c4b040078636364c3ef8543047a18c418d8d930632361420987df093a001c24d824f0c1a41541898da92012180469691410f66344c38886cd1add0b3e0738543059e09e41f087c0859f1f7c2a1823d9246) (ReplayFast.packedGroup 6 0x172604e809901060d2436485c9196e4c441fb83d909ea06a4247877d0dae457c8fc45c9891204cc06781a9074247e41e780af07b2172407a46c988fe120454f9263154919ae1f0866a8bd314fc4004245809e14c404f81ed83de02b60f8848906920e548a083f12366070c857404f83da02b40ff801506161d84364804f0bd209141df84892492111c250c46f1065013e0ff861502723c140a384070092013a122c1ed015a0c2c3b086c90bd2128424483db0f021e7c12291ff261e11ac223479f86f221646e484d9050517a61e585e8894300040f680ad06161d8436482d70d4a09e4907848f0ef60c2c00a81ff0912200c1bc92492006128430885e70a061e7a401c0df091203340ff83cb0b0e16043c0806509be200c0a391b304324452401c121019e3f840258721144d1d860ff8e610142011498f46c987da10d41858e410d92185489281391e0a4c740a3804908091b2621a830b03fe397480186c8815b07b413c80ad019a003c9b8880307b60fb43b0449989321bd23b0c45526661d846e48859019e18d426c83a121e64c3a401c2d70f0720ec0b8915b0e651d866e488590c961364879842c815b0fb413c86a503da02b431a864b07b619ac22a93330e0f0f4438e8501028614dc26c8858815b0f6c33584552666372405680451c620284364c13725fd1ae6522863d170119ae41d817115861b545624635a14a37da0f6c00103da055c2fbc30b002a07fc35285ed0dee424400885750502060429681ab0a9a157c01584b304ce0a422f6c30b03fe3f6c6bb87df09be157c17684b30a821ae41bc826701f613160ef8133028d055e0ff8cff086a0c2c00a80010d4a0dbc262852d207e055c95f44c58aea411406182ed003e4534335436f861607fc7ed84df02af0d2c2af403d8bee17b40ab8e451cd639b41b784c5007917b62f68a51104a290a0abc48102e2055c24784f10ef62e742dd8b7e8bef3aec75a83fb100517b629f85ed079a10fc53a45ed94c6168c5524221801e1c5481e81f103de047c03b9039028e009c18a878305d908660a4870683db1a94110852d03da079410c871f079345ec1144219844207b40f2852d07da1a9413c809b107e42520f6c2210a5a192c32680010d4a08648f7800f091235dc19b8315069a07b436490ca83db003c38a8479023e07b40a3434d830a49ac7ea41ed8912003c09c813f0bfa033c41881ed07420a1e419847484330884325864d07da390410c83f1050e051c3f5842d00920f24204428784320fb472082210a5a193409f9111081d08661f68e410442192c32680010d4a09e423c8287028e08640249101003e12241e9811f0126332a143c3151c821bdc09c813f106207b40f38281004e086c0618833014e437a110c6a5000208848f787151aee0a1c83e8fd50446089c26f81df0abe0d3429ec4b304ce0c5496642879aee1c542ba903d03de40e403b8315109a0bb2110c57507da088414384db828a050c26d86150c8e4bb49a244db87e2194c3f585d70bed0a1e18a83ed0442025c0a2814309b60614958828704b6212a26dc3ed0442050c2ba809700021a9413c8635208a09bc00f820105da1d8432985ed09b614f231ac84f0942062426f863505c24462427c5ed0e86080c42045ed8ca608642f684ad21b246aa110c575000240f40f881ef1c82088492a86f70436030c18a82ed003e21363c18147023e1194425d009213a10b23c1c13903861e0a35ad13d0d6921267f892e10a624d14423c4e30e85211626f822701da157a420c4df044e20fe049855f096610ba41ec5470b1520de328865509aa20da41dca29142e0f3451148038a7e200c6588a44907318b403a8355085920de2448655084e42bc1a98536906b2afc0b88a2289bf089c26f8222906711b42d682ec82770fd42d692cd00c9037609d81a901b91e7e3cf8652906340243258503110610b229fc6c5091e1de47e1853f150e0f34540482f86f60dbc6f945b9a3ca209c22d84590b71083e23b820e905b0f7c1e64829942611144f548278d9a339a2ecc5d9002e195a411c50b09fe0e5a410c3491f65207e37b8226903b0fc4213807d2195206e31082b88cf32fcc3708c588c1f116c1fa86790c1e401a40cc4d90a65205e7a88e6701d2379240ac04b2121203e40789f6807f019c7d3836f06f63e4c7008567007d204e2d18a1090231e3429c845b098d203e4e685a3142920364e389f10b462832405c3db100a202621f880793ee27c41e689b2900b26c44f583cd13c9200e604863d150d20065cd9263172d1ffe4b889750b4625fa3fec203044d084e33081ff04251fee966854e8fef2aec50e858d15e91fd613384ad03811fce4ec844113a11fc64fa843f13d11fbe4b9843f12e91fb64ba8fed12e11fae22d8ef48a97152c03247e992ea1f9e220897c8fcb128427f87e386760e523f0cfe7110a0e523efc1ff0445198e33186f88fb745547a844a784b6188c25347c1972e11045d847bb87ea3f7a3d4c5250a5601923c6c3530c2210b23c1d14d0ca5181e30386cc8ec318542cb45af87ea16ba396c463196d1bf609c8ef68b1f0d242c7462987ea42ba067c137019d183e2ae85ea8c1b122465b90b3084d126e2b5914a892f315421f8c3a85ab17d416a43aba392482c09740cf826600a200ec3df1415006e11f82df003a006c2e18761240e)) (q (ReplayFast.packedGroup 6 0x1a9c23b840b081a177419b4047809e008c039801e8087011c021840a80e71224132406f80de01cc8d94265813e050c86583ed21b609942e2817884cb0c540e4807306a60d243198264803f008c027801f07e212fc09c8538897f0fb4720819b0d4e11dc25f904508ee00047068ee6897f0fc402680490815007e011804f003e0fc41a481ed215e0724294852f0712436c0bc839f1efa153c0c18fc4803f013c1f6801f1c81109624481a10c42133a011c023009e109425f83ed08db04e418a83490a7207b4216845b08da11bc1fa84630a5e188425385eb177e19f435345e985c2080c15b861b00c914162c5806502f2186c88f44f78912068431086290a3d10960118425097f027c1f64425809e1094239c315079e04dc0998405000a06140c3802703520bb441980ff215d10961f68022880b07c40f3852920290f4e30687a1196104ee297818502750f3e1a4842d0a72436c231421b830a1ed210cd009043106f615c82b703c2465200fc6f700020c5417284ad06a60f3c27f84fd0a0606f4097828103ce475c35380c3043608cc00f8266879f0c542ba81f1207a4114061821b003e1aea19ac3491fa10b9680a821e8433326c10f402383920d2401141c989120f441e7911f073e1412011c21909120c54027835303921b6472783d3074209bc13281a10d4e1ecc01184f70d9a186c1724023845219f40c48e17004617aa132ce4f06aa0d4c8048335048b12241e983a108e60314299842f03d2091410e826500510cd61aa8353091210141148227084a061c1708fa3035107261aa835307b6000410c8489062a013c3198655015e010419a90450186080484180a30bd208942a684f7097e1b342698f730392330c62b45e9807606248b6851f1ee61af43bd86e902a60bc42f44655809e19542a0858b0d42157c26f82e11f8d195611482270312385c170820300ca18643d84633862a436c3088405008249540a180c3212a10ac1008185106510166bb84048c2303142a0855f0d42162a202c229044e06140c38189035204ec90b421984320584988930b038645040f342199c821224027821907a20f4c1a9865d043e3fbc804421f83de20640f342198912013c3038219079e4bfc0e1911e8433013c30380011c820c5480481390c22051c10f8bbf0092086420246118272051c0249101212a007c0c2811e8c0f07bc0f384d91d9517a65f68679079a2dea2e4ca831fb22a122e2c3a104dd1416282908c8b1f11bc29bc3f7035220ca0acc4790186411489b404f809e170c0ac45259fb6205411244e3813e05da263c5d1098e117430385c50cea152a0acc04f062e0b6c0ac848909c6163c29b83490a4a1e0441386cd0e15163e271804f0a620d42271c159011e013c2e8831705b6216c32a8657227a18442ea86cd127e163c1a8c3ed0d690566027831705b60b6424486dd06920d441f885e7016646cc85781c30286159c22681770cd22114076815923250d4624486dd0692013c18b82db1d0209e427193330c660f641a88389071e17248f782230cd61be42f445c9862e0b6c42280af0b911be678883fb07fa1be48a193291bc2073478c46f99b6e3a240e68e848b931b2433585e9091e3c443bd83fd26950d4636e804f1d02138c1a48489062e0b6c13c86570b9203348f7800f09be089c111833b22860e5469a808306a1172602786dd1d02138c99982790cd617240e84633809e1b7418b82db04f214ae24483490f0218cc29587a910b60e7c7da930b079e024c04c8e5a8c6718cc32b44e38a62138a36ec3ed0df1138e32a86dd09c51be602786b587b63d42271c6550cae1ad427193448cd347bc00791c28c0f19dc30386508c670e443198396889b1d0c226865088471954423865685930e1c7e041c983920fec1fe81451d2107267c8814507fe3a2a0e3c1c90592108c0e38dcb07f63742211cdc507f6370a164c1d3039a3b241fd8ec28393108c33481c9059119a679283fb1e3d198e33186690df2071c6da83fd1b951be66e183fd1b6519a60e981cd1cea3b0a331c6630cd207246f383fd1b7119a63348e868cc7198c73c45d387c2174a29bc51909aa192429b883706a613f423583ed261d19ee237813a8cd30ff478f466387fa3b8a319c04723e907563198669039e075476641d18df2198c6f781d11e4d072e76a81cb03aa071c79741cb9ee2072c79046698cd23c1a223c07700da07ba122c18703d1013e0278447048917de0ff91c11fb5111e2fb859b061600540ff834901be449422390912202012c02682250a9a00ac137867b0729111e244878103fe35dc26f88330506111c92445f78b3614c42fb809f000a07c22cdc6a506de1bdc21a909b0a120c2c0ff8489069216043c0912500ca1ea472e818924cd091602786a504f2166c066848906920914041806d1cb60d46364809321560f642e94245809e166c06682450d4a09e433586c923de11549998dc90a22192c2958351215e40441e48e5b07e204848a0854d26160f642478fe10f3f1dec3be87bf0d8216748498a9c8ec337240eb902d1ce61f8233dc64d0c9614ac292828d027642ba2cdc245009e1a9413c84550cd64ccc2e486c9069212243c0867b1b920f64288864b0f52123c85782030ef61df423188450dd21b042b580af0b363b045d9852315390cc60268331079119ee1a4867b072d) (q (ReplayFast.packedGroup 6 0xe4419d8143053d0b5e027801f007a01041e583bf05ae1ad2020ce810a36003c1e5831705b60c348488227086207bc0a180408863150437f43c5a0b218b4111403d803e0c5c186803d09fa3a0402790a521b214cc7ef8349215e058421683f107b2008e0908022807b007c740803c866f142401c881f2029010621687bb196d00f601e8431009e43647ef833700820ee47e04041803e0cd402081430dee4c440504337809e10c486c8fdf214a007c40b83b907da42bc1ca83f115f6216a01ec01f0aea10c4244856b009e104c85290d91fbe0f1495881ef013e05140a183ed07b60cdc865842b1eea183c2f2803c878b142401c90150dee0f12218c01f1c791016101927e86570c3419543c595f6089a0e5c61b03950ed618480a2866b1f6c73341cb827210c2025c3ed07b614ec0e5401f803e0c2c0ff804f2506012c09c80a3050e0cd40d186cd05c61a9a19ac01f009607fc67f843502720a1c941830b01460054027900f0d4e197c15cc6cd055e24fc154c7eb0cf905be245868b0861012e00f804b03460ae4941830b03fe013c353865f046619cc08ec01503fe0c2c4198489078611d41e28379023a42440088597084d047607080df0912005418581ff04460aa420385f7019e04740d791488097007c18581ff2506013c15c86a70466426c21a8509002a20cc2448581076a1bdc72e816f0bf2012c032901b0b56109a0b7c4890cbe19cc36684750b5605ba025c01f061607fc94180151066013c15c86a709120ed437b8e5d2136160411984350a1215ac11285f9009612ec03280c30b4e16ac1d0867d026a0cd41ed8f391e9a1af43bc877b0dd2126c33c85510809126e31c863f1f59101635e877b0dd219e44128a6c876b197c84d84350a1207fc7ed82230ce6164423a83b51c810ae600f8405057110968388266880b4a0c10986a10cc20054881904101be165c00880c30bd90ae6807801e850f06dc14342a98022061c3fa41a383fe1492011c6bd080a1de42208fc3004504d632f81348277122421684290e5a0aa4286846f1a9104d623b8ee681fb40b499981390b0503ce3308748803f04ec15c80fd009e04d4353801f07e20a7c857813f0286070c26783891b91007e07e813505720d2409d831507b2007c02786bd0efa1b5c0d180cd001e47bc0798083079e04e421687610c4610921e7c04f0d7a1df436b80cd01e6020c8f79333079e12fc6e443cfa3de04840a185fd080a137c111885b0df1068e353865f06920f3c09c85390e5a10b422d846f07ea2efc85284a703450f3e1ec86bd0ef23f0c1e7812100461104202c53f0d71008e01185dd1c66209454d8573149905c6216872d0be215ac3404135857203f409d801f009e1014999817107e20a7c857813f028618746e48389026905c600f82b901fa1014350813b062a0f6402783310936110440081711502498c542449ba666126c2ee8601019a47bc32a8633149919560cf91e88c03122499983cf027e050c33186011b9118ce17f87328bbb2e240b88a6c8937315c9318c508277126c06682b907b203f400f804f0276177435087828bbb20d42ee829f02423f849318a268c531b3411345c5977e06a4852916d0cf9126e15c80fd06920f6400f85c5241e123c3bc8fc31f7e126a2e2c04f003e0ae41ec813b01fa0d242ee83f1053e1c64857813f21b605e4737839f0b89177622087f68b8b465c387854e893720ec0b88ac5160638cc8fe85f10242126a267c3f10f3112fe1a784258a6a0e4e2699130869f0d3c27f842c85cb122c0d042d7872e0e4c26b9068857303f416b834909120ae4036814321564df472d42d785ae0b9407e8349003e0f8484c91f7072d0b5e21282e501fa007c1f080cd0692013c1cb930b097e04e416b44bf89ae41a44104425862a03f400f804f08170d242448397261623948844331a2820cc47fa909485cb03f415cc349039103f61f683db003e0b9424482b901fa4dc406690990f050b5e41d81710e662b141808ab6857340b415d8077215503f600f82e526e2007c172840b009e14ec07e8dc905ad03f600f82e50816013c29d9099057203f47a6440b85763c4a172c3ed003e0b940a1804f25fe40b4718853b04b20b5c09d844505710b961f682e4880b04e421242e587b6007c027853b1e9a3ce417281d91bb50b9679c801f009e14ec7a6864302750ae655c8171143504ee5608171144903f607e81711582144c55f4047830e4c7a011caa302e22ee200fc04f062a007c09d806d013e050c38a907d1cb618b40008d771faa088c0ef804701460ae401186230d9a1a9a023c833008d0a1e31182b88277007c027813b07e20a1c09c819b1a5e1edc353861b0c461b3472d4287801e0fc418a82870a7242bc03a80cf0bfa396c316840502963f5407f821c850f0fb410f411f828e10b408f8ca923ad09961fa86268277007c02782e5001e1c548f78d7704ca12248f7800f062a04ec03a85fd080a396c7ea8005050e19cc23c413b869214e42168ca90fca07bc09d81e685cb007c02782e4850f033c2fe80ab050d0b968f78715001e0fb410f82658272051c011811f0f661a9a10fc4890432099403b8075088e181c79a821e84cb086417290ab0a12181a023c48908561edc2cb92a0804712240d086212645007e00f809f008e007c011804f00e70fc40cd809b028a) (ReplayFast.packedGroup 6 0xc3401d806d23de0104113847507e2122400f90f9008e1174033406d8076000418b830d05f6007c0118715001e12240668e81008e0f644ef8349013e047c1cb80751cb610c4855403b80020c5c18682fb05b6007c01180cd007647bc11384df0126157c1cf804700cf0f649a783da808f1ccc01c403ba3de089c111855b0846149c21884c68047011c01d80011d02007c04f831703860b6c17d830d0ad6429486c9341066e42bc0b091d707e2183c1ec8022808f00ec0008e810a62212489e84a304060e7c0bc833709c500ee0008e81038a104c1f6803b008e026c04b80710286051418b82d905b60c34904802925fe47e4053835302f242942998466808f00ec0008e81062e0b74186821907da12242238fd121c2429486c883d0a8e069c3d1403b80023a040e2841304f20c5c16c82db00ce011c04b8071028605143c69209005247e405381790b1610140c2803b08cd019e00f83db04f2000418b880505b60fb474080670bce023c42086f7202a079c81582aa80cf007c13c8808807325ec4b783cd1301008e278880e803328344bf92011429000600c830900ce003c000802300ee0f140138005115a03748084023813e079c0f78177031214a405686a723de01e2000c06700320c240008023036601dc81c8e5b0c5a0f1401384df01460abc01c86cd03be078409786a71a5e0882011c06700320c24011806d20fa050c3c3862d09be1044311862100f21a9a011c01903ce07bc0c4802280cf019c04f806700320c2403981b303be078c06180e301da05e41d0826f018a0f22076c4051d41038e25290a502f20e8413782290aba0a5c35386150ca5030e033807300321a8431081df0612007c09c82b705c20894111854d015e34bc66187f080e70064033801f0272104403989de815b12240d086190a3d019e00c8067018602b2062c22304520b842f486710d9a0ac42d740c386120d240f6852f018604e409d40c38912068428f83f5039502b61f6801900ce06cc18480ad21fa030c06286910a661a9409c81bd01261c72062c52d09a6429435386d90cf9030e18482790c4214cc2698139037902b600083db07da006403381b103660c2400f81f1207a06240c3802701ba17a41da82af085e03bc2b591f1091e34bc3bc877b100e3efc37480ab23fa1b844e640ab8dc225c2033c01903ce07bc0c48067004501e603c861b00ca1b343fe40798dde4344314406783de14a40bb81e7031212241a484f70d4e1414101839f01da089c92a813508d9008e34887868033019c38a801900ee40e472d862d078a40540138fd5095a099c18a821c8033006404f806720fa01b43168fd5078a038c0558e5b018a009c244801f07da008c03c90ab2482024c352813513bd008e07180ab078a009c72d871506a6030c29e855e8033019c00781e703de06240c2802302ee0d242948019076e02b435380c300ea1edc18a867a818700142448e5b004e1b343398794815b0c3433d80c28033019c1a4848900f201d469a829f003101e672d86112155008e0c2818900ce122400783ed0d22087c35288392332008c2168427062a01d429b40238e2a01e472d83150045019e056806700e301c40a1884a80cf02b404f8066819f40ac6ae822480cf0fb40e4831509120f6c1f680ad003e0d541a98143028a026c06791f1100a123c3bc80670d4e086c0ac858f0855056686d82570db2091433e4067862a050c067809b09121a940ac81e500ce4254308871c82b3026c0f484db256206243ff880f0cf635aa067c09b091209e425c80cf03ca14cc0629094819f07a495881890cf6153c21540c38916109c214854f026e496407f87fa815b030c0678473106202b2067c0c302ee11ca061c3ed09120c5406190091caa3f4487083d10a8e3a843c4816e81870c5400083ed0912079c0f78189030e0614815869101861a943268527039219ec1aa842b027e103c78280cf035205648fc40c38c0e111a027c3df141d008e212821c803f007c2e18022807b41541d581d10d2e320a011c04f004603341d9801f1d0200f48fd83bf09360f640618143053e0f3a061c0c3003e00f48fd83b30046013c24d83d9019a0efc740933303a20f3c1c483f10236103c74c90ae8187007c01e91fb0766008c02780cd077e0d240078e8126661f84641404f803e0d42011c01f1d0200f48fd804f02f211ac22e83a1066a09bc0619101102e01341ec83ed0a7248bc0114335a19a0cd40a1853907d911d625781350156033a0e1c17908d60e8422383490a72447c0e180ce888f0fb410c83d08767007c18b82db038a104c1d991ef04463f542238143028a027c01d81df08cf0fb41ed8f311d7a3e9c94d870d1d25111e00f831705b60ecc8f784df044e003c740846703de111c809901501c612ac055928306a2157c09a87e288cf144400f831705b60ecc8f782270e2a003c17d8489007a47ec0278351069214a423383d908e9119e2a680cd1d0212ec2ad84670046047a25dc6c90e661e7c24743b3803e0c5c16c803d0766050c0a280970136482401484a7874205e21d9c03d003e205c866848902f20fb423583a1076614e421380c30387070c140449b8692122423ad34f215611ac03a87b684cb099421643bf87c21e0a16bc0cf0a7100f601e801f009e0efc1e5800f00820b5c9b8806d20fa18b472d84df139e))))) (q (q (q (ReplayFast.packedGroup 6 0x11f41f0848f0ef21dec7df86e90402087c69c8d4d1715087e9318bba843b0db458f421b8196046c10d4219831a3d4a102c3e1244d08065da8d39170d07b60f08b1483d311142208c2883cb2d3c21f8b4483c310ec00d41df96de0db450a41d5886627c2008c011001a04f207dc1d5105e03ea0eac36906ea0ddc6fa41d19bfe0d8c6fc40fd88ee03f2089c26102260fca0e7c5150586070a0e5c25b20c214d488684ff096d0726243841c838f0bd490241c39e7637347674177858205da0ded1a10fa506a60858006834305d456d41598ae605646f14199845a0a8201bc3a3006d06462ea82c4830f0b8411e417985e20a6a039c3111f4a42e4039869c82ef14548f141718222045c014416f88ee0bc49018153020602bc20686711fb505a6379907882cf39442dc416182ce05a430141598fa61c8c3e8872f05a9037606e907882af06147ea834d254e4cea09dc54d22fd047e0f9919a823b0bc420e41198f660ef410d410f885210b41fa9097245903f633e8e29127d03ee7c683711bfd03ce3aa85b281df07fc2a840ed8b6e0b0c79f40e781f2043a071c47f0dce1ba43788fbf0ef61f248fe8fe3091d0386102802881bb1bec3ea8236818b0c340ad85c28133081404c40c385c20a2a056c6a523c9029e91383d90dd200e2051c4dd049d02861f086da80cb081c032409b8b320e6c066856b02f100de7df8fc31c6600dc09092da81330c3c841409785f2039a049c0ff223d01e65068773134901de1a4807080eb061c01440738a124a2a038cfbf1f8612242bf8e331ab211ac30f406d9dca2692035c481059d012e05b8c8e803b0f8400e40478612420a018c03100d5006e000801a808b07fc67f403f8456100201cc7cf0dea1f62011c0f9000d007e0f586768003000418583170072000418581ff007a028c01f8139050e122400f86a70d9a068c00081ff19fe10d432f8139050e005418580a30571007e01f8001007204e400a801f0d4a18548658022807f00041718039807e000400a80450d4e012c84d85870b0200e41f8847703061024206867d22f204fc14f4039803e011c01c404b8cbe0c2c0ff81a30a9a19cc015811d0465011e000801f213615ac4ef87e90fe615641ec8824808b122401f8001002a0c2c0ff801f0d4a008c1f885e7008a068c2a6804700560bb422f90f8808f038406f81190346005402381fd212245348a74047802a0c2c0ff84df0446157c259858104ce0de42629248808b1a9418581ff06de166c37b81571cb9008e8f8830b03fe203c40680231ac100fe01f8000808320cc079403f802a07fc80785892082440c0d183790c2e1534015821304ce03ec07f81fd2656088a01ec02b25024662011c7790ef615443df80228073284c4fb89cd053a2772011c7ed12fd00060118001091200e48169333027246ca01cc03900da008c000803d008201c414f80970286074201ec0390912007c036802307e200042f388370ace01042268665073e00f414f8143008d00f628c83db07da365c402803f0806311201cc06d00020c5401c803d266500e6020806d0046011401c829f012e050c6e44039804601b4022804107e2007c000853b07b6012c6e480391c62183441440458082008c1f88045053e42bc0a1864b1b91011601185e70d4a0104244806d000201141ed83ed0c9618d48cf881d1cb61c1a020c06d0046007c0008995008248844b540718a760f6c1f68fa71e62073c7bb406d84f2008c2458323000203f4186806d008b007c03882591b9201140a1806f053e0282038c98f12d60a944c9406785f23812011c00100e6008c0389333061200f609c9333205a04ec738842c804701cc01e8023003e000403b89df0692025c0e881d50286027429c842d012642949a087750331008e00f803d00e6000403380231016011c0a18810808f1a547a1402380e600f403a8349062e0b6c01183d90a55008e00f91f10072011c24780cd0ef21dec7df8023141e0c6c50a4075803e202c01ec073061a122c34d832b20aa09e4000801f13be01dc01e80990286051404e916f0a7214dc0c8932f03a901ce18a800100e640b4999813900ea01e429c813b0576024a03cc01f000201cc999845513bd01d600080fd00e70c5400f800100e601e4353865f00ee01d41a480971b92096404c8143013a090429c842d08b60fd41fb80930b8a436a04bc349091200045eb80930a72109c09c925a81270d2400f846b08c64d3c06683d9008d01e60398489062a000400f86a100ea01dc0498dc908160e2403c40938692007c0a18539085a11ac3458621269e118c1ec80cd0fe618cc3f440799b92239429a836709aa136430981c720f627ca03bc9910882262203ac073003e277a023c039008e0c1c18189be80e701cc1a4800108aa1a9413c8315003e019c19880751dd601dc1ec83912616192c16440778d4a0cc400f800104f2019c1a491f10912201c24780390ef21dec3df807709ea0e842bf8a0f2352285203bcdc90c9a1be40e3407589120d243c08279003e203c3ff860d08de0fdc2d68833259a08043d484f51b9101ce00f8279101501c62459055054d01b6245853b11ca14d426c839309a60cbc26a8225081e08048804067931e260c41689948083261c4c78983132a00ee1f283cc80470f4c09081708003008c0668001001e0c5c16d82dd05f6) (ReplayFast.packedGroup 6 0x10ec5a740d1966a110459e407b80f60042050ccbf03c20db437887c9014102a612d813d238d001614480050279028e23f8aa480f7096c6574037887627f2009d0030382140c1cb401186160c5c00881ef0cbe04f409f80370152004c03d8dc90a760d3c29a84a50bbe134c31382a880f7400c03d81b9085a058c65a825708b2097c0684013802207bc32f813d023602a4122823e802307bc01b80a30616051c09080a90022083c09b80e11b924cbc834824b002603347f081e10f721fa2070c4890242400c0e08503055a0ae428481d708c60f6472580cd072a03cc4ef81e908fe3f849138a3081470c2c32f825b010a475488e81cb1cbe17346e480270e8100de0f7865f015200dc08d8117027e04f40b8812b01c211c408783d9032e4c440518338821f483c35e87790ef63efc374814b054e489c15740e1861604fc08b811108e21224087835501c104ae635812b15e2110457e412b88664d8c56c403783de02a40a3812b0022083c0b8830b026e048401b83d90572004c2b58cb1161a0fac4ca401387b20924173933b0026392c93083da8573400c80b81c1223e142498740378d7a18f43bc803715c105c650e8441144904ae0a3865f061e096c17591d5223a04e472f91590b9a392c0e5817102560e6415c81eb075a0eec10390cf1942262a15cc1b70a1612da122cc6b151a10cc21d9363180907be1858244832f0f64985853b07b20dac1cc90a280f7400c0f781c0802300440cb82d904ba01ea122c0a90d4e0c5a0b8c395234504f612d8085013205c2054c2b9062602a40888117027e402c2c4904108e2462c070824b05c206e4801872d231e12f449c40a985720c4c0a385892082405c122824905c20b9c72f81970152004203dc011027a065c69a807b22350ae612d80850cc202640b88e5f223a4104013833e855f2acc8c28aa882970abc55740138952065c14880128133052c04c42af86da264204ec09d028d0aae06391e6854f26548c28984854b276c0609227167d0a6e80f8980852f0fac1f289e881c70be4071428787ca123a0f7c50d085904be2c2861d025d02a6189866103de0a44176854f015204ba079c0f30eaa141c35542658d3e339a070c0e11cb90866170821905d1093e2f185cf050509168209017243507be170825f035a09220d7c1af0a5207ba0b1c2650851053e62d9363180d030660f83eb13b502863b880a080e314c40f8401f8036025400f80710182053c5ab40c189020f7c06082de829f058c16f410785ea07d418186590ee21ef43e287c70c061c6c3618253092a46dc0a84071951601b600d81bb146900e6894820512fd007e04a814f003e0004291824500da283c37386e900e2041c01c4245905a06ec4d5401f812a053c2918481003e01e600080870ef6358403c8fe500d9021e04386e90f7e3b9484989a8803f122c13c830d041e1a8436886990ad6187491d83df1ac21df436085990a9a007a0a7c0950002053c7348245049e09be51c92631479093e3c581bb1539053e0a7824592da06ec4bd414f829e28e43468a3e829f0f8491381bb029d09062228b4081c7038c0a84229953e26048448a3e84431dec35e421f953a25fc3468aa484030be424c41e983d2316421f8c3e83db267c22089a6814b029401441e194761104519414f88fe2a7a073c7bd0f8e3f0c361815d105636c200fc6af003d02f605e810b029d028654d84411501025602589ad16f2028402580e7012a023c2198b7281cf006c0258b1516f2012c0358a40812b012c5bd89ad012a07b2050d26316f902560258a41090202540508b7c812b012c5bd8a4106da1b9c7df843b16ea02541938b7f230a35642208b710be234bc5b94095809611dc2208b728097039c127821f03c20254025801b05fa199c9b18201135d087e0f08095009611fc00d8221091e1de43bd8fbf1a7249d452141e1812a012c5288bb50902006c4df83eb091e1de41148fc320f22e3204ac04b03c2025400d821d048a0f84183847f26c6346424785f10ef23f0c71981210e122e2c0478b80843b10cc00d409588fe293c52586a50ada17440b3855b1ac2291c0c88779012a290a0f0c04b17761a940478167173a10cc5d3404b809607842408667043e44a436a899683c3012c5158a51149611fc312896e8097012c120821d09020814122404b843a120413781e109021a9405685d508b2117406383e1244e123c59187791606012c2f8843f1c7615fc3278383162d09be4cb82cf137108765158a5108fe0872127c17d01cd09164de808f13650906590808f163108764b78221244d078659086931765039e10e80e7149a26ec1208b1f003612040f0875a848326ec11ec481014107863bc877b1f86355483c825b1711039e0f0821d01ce12048948997046f0be4116c3e1244a3292073c96f149642240f08a2a80c301840738150843b08b410e8bb709022ecc21d82cf00362c8210ec21d046e2ec45dc848113760fac581848f244e1de458f8fc30036106c7194237890210ec11b820f047e032a11bc2370f81087624086a101961f0411b89bb173210cc21f8ba300362e4482a8327043a2e2422d86e705fe3f0c0ae81210a7108de21d8441003626cc3498b18845b2934527843b0882291c1078a44845349d43bd422192de0fac5254129825218f210fc9bf16462ed43128bba8403)) (q (ReplayFast.packedGroup 6 0x5c02380b3043e094c32c82f704521e9c1828ead12f5011e1348011003e10cc018804b12ea2a1c3468a80808700c4134801112da00a400f8043147e1a8c21c843314620274519404380620044025868d147100c60238043002e09a40148011003e012c032843304b602cc01889f505fa27da032c2690022007c2198043002e00a40258065263202cc0b9825303ea0c0c051865905ee1acc30186f50e2e41e494a849513ad028e23e803122d60a92032c14f0062041c4f840438052010c8ce8065008502762ed92e12421019612d801704d200a4008801f082602cc219809d05fa2d42021c043008f05f4014404384d2004400f804b00864d8c4cd935f1675010e4d5858d16d5005e13480290022007c20980ad08c21164352856d0baa197c3288657002e44ac36880e50ac612cc2a280470c5d00a601482690022007c23e804308760b3c54d404384d200a400880c1003d00a601482690022007c025843b008600c408a40438876148c4d3402984d200a417585e10022012c181811b003e11f421d9285014605747e1877904d2004400f847d0073007424740318d524a52014c2690022007c2098a8d04d20044025801f082600a47db801d019227f2014c269002210ec00f4011805200c40088065008603c423e80390022010c0788065018310ec51d40118052083c068801080c31ef43e38fc30d8605747e1865902be0584030406580520194018d2112632063408d85db018642d418580b304be097401840a382420ec4258409987c226aa032c0c50022028c014811b01c2170c1af86a700ca03c4060911d0132096c1088085026d0306240848f0876030483c86f50dd21efc1b68a110ee2282a060c0c1183a42244ec40e1818a004405184810052123c070843b01e2034603280d081c32d9c1f589a680cb159403240d181460342062c7ad0ef23f0c00880a30902170c07080c50d4d0386051877b0dd2170c2b287791f86004401480d100ca08fc83c8b3f1a9a266a032c11b025e038403293170516465c0c6825f035a152a032c5e30b9e0192070c2190b9e030a068c6a70b85028e014808f008700a42f0811b002242d46a2931701860b6412f825d031a00c61418407049900a6014803101a228fc02180a303c103460188029008628e406885d501e628bc18083df1a3217c4352865081a300c401481e0813b2d4c2198b5c8053010c01486a50b8500a60218081006200a4070873501e900a6018810f0086197c77580d104b6021409e80990272027401440d18062034417f8eeb021e12040f68117002212241a481af02c604840ae863d0df60f641f587d50d0e2daa01bca8108662a2a018c043006e028c2ea80e30ada1a94063854d08d2158432b8de902d202d41b68e3f0dda1c6c10a8173051a04fc0a28e11006236b20b4d1f1059e25ea01bc0e300862a3418580810fd200440b4836d006e11fc37386931f7e2a6c8c28a6a82d32a7c14d89810dd20fac11040f38cbe04f427240e38902038c035820513e1038e071804301e610cc035807b141e0b7c0568ee508b611647dc40f385ea038c220806b18fa0c2c0088a0b04da0db471a8c1c81c7020402140a386261a7c2ea854904ca116498a869a8087010c051896d0086028c0b4818b133e26ac4d28201086610fc71980e305be267409081031dd603cc0a3418b8146010c0b8c99f03da10cc13c82de82d3028c02189a88147028c021812a82970f643ee4137831600a2088c481014102a60308e328147010c240912901430b3c50640438086028405180e1021e03c42e184e70d4e41042a78565040d010e02180a30ea202a4078843316a62d449b182fd166902a6134811101522da45a88b3f16de0fac21f863d16062d1c09093208153120417c80a907d6123c3bc877b1f861ba43df8db122ba0ffc43c8b531c6601843d540a98daa2daa051c07b008709bc02190b7153a0fac91380a90145044630a86fc81532a14219921501e101be9318a38808732fc89481e0806f06ac8724011802200dc021811b1c5217847dd828c8087004402189df00de04444fe406f808600444ef843b02220b7a003ce33000e1eaa021c011006e197c0548043090201bc7758137022e489c1f383eb01e630da09bc011006e197c054804300de3bac2208117088a120491383eb01e6309208bc0f3021d01be240806f01ea12041b692270dce0fac7e18c6520f2307207ac0e116b101be21d844116921a4c62040438022020c54681e11dd602d41b686ed0dae03d41f383eb01e629d201bc0430022045c0788eeb006e284422280f313d100de00880370236010c08b80f1250a16c4037812b09023bac75187c70eca123c07983da825744a44bf411780de010c21d8115a2522842037c037008600444d38445022a03cc4ce4037808600444ef8111006e03c2021c04300de01ee240820480df010c050811b0022045494285b100de111407985a880df06fc55040438142046c0088083022e0c2c03d8115250a471c2d882e1049e04ac07883f10912031c03791e70052010c22e8251019a12042e9412b88762db459e816922b9045e05080111476111408a80f31461028600880a1022e315c219843f01e2044461e41178876110422280f10222309a050c011014208f407080f1021e044677580f2821f0794220824081e70aac27a40e18866) (ReplayFast.packedGroup 6 0x2749b18659105a271c4eb82f3061201ec04b409d8062273424e8a0e8133000416f8481006202644df89b91ac2028c3bc40998132000416f809d0142023c053882d0002075416f40a7811e00c421989f6814300c4509882d141502760188a15105a283204cc00108760b7a043c43b1391020624e897a8077087400340018002001a018c031000e000400cc751208216241bc803d0032084a01cc47d087600e2018ce690061006e00d8006806300ec0188007000203c423e8236807700c4003803b000e000417c884301e100ee00080f1087610cc505803b13e100c6003800101e211f40188095137a010c5d94031800e00040788087013200c42c68a610102000407880870b1a10ec550403187d60004078847d0061026604c800681031a8c040409982fa0004078843b1421021e21d843318f600ec6294081861a123418f85d9020901ee7e18fbf0632057c11891fc80f310cc00f40779ac22972032cbc700ca2f12037c27703b901b6209812c80cb0f7c1d4404787ee0b5a00ccd87003100fe04a8b76803f09a400f40298626056a010c4890eed00661708456802f0a3c01f4007800e005c0088019090203843bd86e9010e35342bb8b30803328f4037896c802f001c00b808f08ee1d1c01484810042006400883db003a488421d80468033001c00b84770e8e00a42408021011e004424787790e7e0064023c04716510066240848f0ef61ba43bc8fbf002210ec00c8577165d00a60088a2d147e1bac4b640199356488c4d3400780ca1204102800700ca006408a843b01e2120403c4007802e019400c800708ee1d1c2408205090200a491082df087600741214019802e00ec0328017000e023c894848102221a4c1b68c7f0dce488400c403b8d4613e2003c0650902001c1028481059e279200cc0a301e1001e894806509021adc00380a1002e11dc3a38065088a120435b8a0b142600ec24086b7141602b4509400780ca120435b8017011e01b40328481141a0a5c247877b0dd21de47df81df0032001a036c30d0d4615842eb831e80d71bac4be406580ca01b4032806b08a604ac05a836d07d603d2035c693025501960328017011e11dc035897b15360db437387471f7e2a7c8c2843b14d6038c545406b802e11dc3a382cf021e47c2032c06b00ca01b68948a9c80cb01ac032807701e209e4036844514f242244b9407788fa1a4c21c897280db25f48448aa080d701941b9801680cb01ac03683e500ca01ec03b836d01aa25fa03dc6e90de21dec3e4848f08fe0322032c01700d601b4047806480ef11fc14d406d92f62a7c1f3816c80d704c44b94065888a2a8c23f869312f9005e03280171466267c240801101822c9a023c6eb05bd008604c8046802f005c035806500da008424081ed00f61b82036c065002e0342010c44116cd005e0358065004201b4083801680db12040088b3100ce2cb2010c06b09020194036802104f205c437086e908661dec3b58b5680430194035806d002f120403b8017060e120437080e50dce1ba421981211f863efc3bd815f0d0a008424780cd0be215ac1ec83eb0e3a2d5a00bc01116d6005c03dc3eb244901de4d58077087e2672036c6a500222cb44cc858d0b860252035c065147201940088a2d12da0fac37084410dd228ec3bd8433091e28d423f8279147d0196008806500d601b403d897514ae0db437686e90de21b043bd87c90b922a04541843b14fa0fac35e86a123f615ac11d406d80ca01ac03d8a810d2611f4362827914f901ae032897500d627c2032c06d01021204032809d014e168c220869318f5029e0088693025d0276036801100ca02ec089406580ca020203bc6e108661b9c03b82de810301b400880810fd202742d18cbe813b29848448a5c810301b4008808101560274053810784f210cc07840a78b46087c527409d802201b404080ab0ea2168c54e810f0d2502064bf85a312e101b6053806d010201ec2208a9a8103029c08380a7002201b408b84410d2611fc5518081013a293208bc117025f11045f64117820e110452f40a780da48e403580a6822711044e440a78fce01b603680658902019410280a680db0194053806d06da1b9c7df8433151609e41a48a9f224a11fc535814b244d01b6352869308f611f40878279209a01b42c48a46821f11fc22983eb053602d407ac7110dd902ae52e869308fe11f4531827914b1029e00880a7015610cc16f827901ea283c37080770dcd03d600880a70156120407a8d608157120416789c6814f25ec05586e90ef610cc16f827923e23582032c0a7247a10fc2208a770902019491340a7802210fc08784330226045c13c8131090204bc24080a70dc104c653d816b14e904be3498496822f1e6c1a38a708227279403587ee821f2f3c4e08a55020f120434940f58b761dea079c1330272099a072c4810a2d038e09c829e81c3358424783e1134903460088b2708822cba064ca9f0ee22a92062c1310225030e52e8a6306420252060c3e1006102ee2208812815b0a1c003c7791f8638cc3bd86e905ea460c90980bb01f23f0c32d830702c2001a051cfc31f7e1cc4719409d82aa4a3c0e3406587c2279a023c011135600c4599404387d600c6372848e8053283c16789aa802f1b844e6836d16650046014817d04d20044025804303ea00c4014801f08fa))) (q (q (ReplayFast.packedGroup 6 0x24418381e10616127c060802303ad019e0dd81d680cb04e430d826321960192003c0070341012e04880d7011d00f60eb804b1cd2075417c8659015a02ac00486a3014e007c03382551fb216dc3e187c70f921ca436191ed02e600f417f836d1d821d1408380af03e6088a025c04b01320474166803d03ae02ec05680ab0616430208ec03d090e075c00480bb015a02ac180865b003e019c12a811d05e2087c1688ead020d012e02581d701ae00f2025c09902c6075c115804a82c700f405680ab0cce075c004937f043d02b60eb8009007a08f403381f7014e090406b81630132065481886f50be217cc374823f0dc234bc056416383ae09040fb80a7001200f411e80670d4207547ec85a30f7a02b47e1819b252a058a120c1f7014e002411e80670482026435090b103a9090605d803d047a019c05887ca83ef002401e86310d46087c04c81f7017602c416886e706da041a11ec01f03ad085e2528216847739f476b41c382ea070a11bc51505861912118c0e5058604da116c2c3038d073e0ba81ce80431984235839f0a9e008204dcee50dda1b043b183e30aae1ee404d83ae82f709541788577016e1b9c376817b0dae331c04c418183661b340c0415782ae1ecc0604221a2520452011c2f90442121c32d802283a307441bb837506c237ea114c35d056907460e8837b06ca3e6a110c4871695087e0ea86a5014d008e2a98022800b096c00291d4843b17c42f9823f02724d5210dc10502ea04aa0d2c197057a04aa0b0c13d2239057e1f1827e82931d8c9ab411f8c8606ba006c149080e00ac2a6800d1d3502a605182f30cb2077c10085a302da119402187cf1f7e1ba43df81a502a6424c08f86b28063007c01880c3234a05c201ac7cf0faa40c437487bf0df64634054402385f246a41ab8cc30f7a00d47e1816102ba008c0af40558c8607ba000c00100a902e600080b8843300042e3418f8002063a10ac00107ad08260008b9480130004004420780021d7a102c0010e490806000820883df00043a641ed8002302a0f4c0010ff1079600089d483c300044db41df800229220eec0011759075e0008a0283ab000463841c7800231d20e0c001089106fe000844a8373000422741af800211420d6c001170906860008bc2832f000460b418d800230620c5c001183505c600089ee82db000453f416b8002313a0b4c0011511058e0008c5c82b700046314155800229ca0a7c00114d1052e0008a5a826f000454a4133800225e2098c001165504be00089c4825700045f3412980022fa208bc00117d5045600089a28227000459c411180022d8a087c001146d041e0008b5e820b00045b040fd80022b3207ac001157903c60008aac81cb000451040e380022c1a070c00116110356000898c81a3000457340c980022c12061c001140903060008a06817700045d440b380022eaa056c001189102ae0008c14814f000463740a380022a5a050c001186502760008a98813300046394097800231e204ac00118ed02460008a08811f00045d7408780022d92040c001186901ee0008c3080f300044f1407780022e3a035c0011685019e0008be480cb15a42d7405789b241ca027c00118ee306c15f8bea808b0004022404b80022ea46398c7103ee2a4a022d2631759010e0008a8915324cf4524403d80022a4a01dc00117ba296c9b18bc2807304e440d40378d1e18843b7403180021c0200fc00100ad00760008057086e281200dc2bf0bf500461ac8090800f00040d08b388003001c00880150001001e00f801d0002001c00d847d006215c4168877b00ed00c600d847d0002001c00f801d006227345f8857107d646d200fc01f003a0004003803b007a00dc5f783eb1a3a298201bc01f011e007400d8007000200ec00f803d03fe0c2c1f08039075200da01ec01b003a272c0478086807700740188007003e2fd453189cd007a006c23e801d00622fc41f5848f0ef61ba465282cb0ef23f0c000800703fe0c2c83c873300ca03341da804518021b3407e401f803e11fc00e80010076270c5ec83eb0d262c9c68e8a56806f1de47df8d390ef61ba44b88a6114a6329445482cb238a297a00fc01d006200ec5ed401d803e1bac00e801f006e006c23e800700020b440404037800e1bac0008a0d05a625fa00fc2f1003611f400e801f046e007400d847d05e2027400fc031045a285200ec0010616127c00d843b000e000423e801f03fe0c2c00e83a900d5007e0188c7d0086284a000c01f009600c454f804f00ce00dc025801f00022a2c0188a9f009e0f8452583051a3217fc53582eb0dd62972033c6d5153900de00f8001006e012e033804b0035019e0188001240e013c00f807b14a201e46b0877d0d82019c00383eb0062086c7148a290a9a46fc0478aa280f71a3404a40798062010c5314067a4c6087a025c01f0062013c00092071ac21de47df877b0dd2019c025868d08662a1a033c0310aee030a027c01f006226044bd882d12dd007e03d804b0a46013c03d801f0062283c9b189d704b6012c21d80a101660752027c07b00961634025882d00f2007c2408031009e019c50a404f80620bac4ee804f025101e6025882d006201e44fb407b80f6148c04b80958dd6025204bc095090200c40218bb480f7120404c807b012a12744dc407b80020b7c04c83030902) (ReplayFast.packedGroup 6 0x1a8401881ff201e0064820800d05c6185c109826701e607f401a84df08f20084020403583fe19848079041001a037c0d18037045e084c207859701fe014402380ce8063007401e86a1000a00d4018803d0073498c0024035806a0074350830d0d46009c002814b01fa04a401f80d70606015c89191e1047e11ec0cd803905ca01947e38569017206c42be81a705c2398c31684de80af0be432c86f50dd21efc39081530cde0624057854d044e07cc101835d046900d600e86a10d46009c01e8005006a498c0c64035807a001401a9263025100d601e8005006a00ee93181c6806b00140148031814600ae0ee80d703f500a62db82f30cb20afc12a8fd90f7a1f0c3e387290d8609ec3028173015e088c0f986030da60bfc0ef4027803e001200ec0090009006e0a582bd1e1d002e005814f000a007c0a5809d05e21f2c00ac5f50602196c15f82551f7e1cac00d86030d060a840ef81f32419002e002800b031600f49af81ad061600540f6801f03420bc405b8ca501361b9c0778112802b007c0d080232445002e00e800526fe009c01e808f000a007c08b829d02d60a8c0ad82f10c6200040058015001a04d41cd81a3016e32941f1813a804f4dfc00f8117057e05ea00ec207000a007c06b801d007e023c24385f50d0a008e13e87ce803b001401e80cd040e007c00a8117090e17d401d86850f9e1f4c3ea86e90d821bec7198121003a3b94098401d8616033400f81ff213612842b5853926de086200ac0050c620c2c00082f105460a7411c815b02d611dc005909b0b02161c0c1867d0a9a4a0c05b8ca507c604d40a486ec8017001404380b5013500160f48023018604cc01381e5003a09a400582f9000a02440c78034800b0c3400283168017008c002800b004e007471e80c1019605c401e82690266079417f8413018607a4048818f090e1a1481887cf0fa21f5437486bf0df638cc091812700520bd408a801503c202f40ac80d901aa150c2b7818508861d5c3828079068205fc1a48f02805304840a8810302ee03541d8844300f10076002820880170b7c00281330046002c097802703ca007483c81710dea032c3df80c1235200f2013c0051d01002e002826904110016011809903ca002c0f08005025e00a416f82e3004602640f2800b03c20014097802905be04cc061812f007a02440b280d50a2a0b0c35380b10dce1b840b883f102de0354030812e800b002c0f0809903ca04cc011825b010a001418480c306be04f40b08e5f004e0a44015833f045206dc02b90428057005412d80910d4e09b40f580d50396471c0db8dc8805304cc24284130612030c1348437007a05c401480910d4e059491185f308ee03543e887d520620b0c28a86bf0df603343228e33083216c433e854d069600ac018909b00c3070c08a4031939e3de47b68217078e0f02014c0c3026600f435080c10b6e3f643de87c31f861afc01480d525f608da005c09903ca04cc01180c30606002c09780310d4203042d18fd902e21ef4062819b1f860b7c2429123019a018421e807880c303043e386c31d8202bc09980e7017e13d435681148063008c0618133001604bc01e809903d202442438fcf0ae61f3c3e8907f19621ba438986bf01b6036409080310be6049403081030212172c363843d00f202340a3809f01aa0b0c28a806f046d01862438fcf0f9e1ba4901403185e207a438181508017075c04c81e504b608ac09980230186019c00586a10182123403081710062464408187c5223a32cc38d817300e612542cf811480c304cc060830302360fe412d826923aa397c2d885cf22ba147c17282df090a0182005c13301320794033802303d202443538573020241fc65886e901b6036400582eb02e1002e184825b02420acc15b850d02a2040c08580f923aa002c89686e300d9019e12d8309059a0be406086a10122121c2b98cb102420acc15b819d0be2019a04cc1330046030c147809903ae029c06086a10122063c243936302b23f3c2b9903105be03543e787d119621ba439780ab025e083c0b880ad05ea046408a40ad82423f3c3e886bf0f9e1ba40ac80d502a2054c08180af0762055c03c81150a261e9c14991e281570bfc1788255057e06640e440a780460264061865905f2029c09785b71fb21ef43e187c70da61ca436181f303ea47b4760811502e602bc11140a783ae029c37887c92351029e011813303ae199c35382f9013208ac17f828f01863b046d880af0206029c0b8843723220b7c3e287c90e3602ac06a83ab194d02ae17c86590155029e6d881031d8202bc0eb86670d4e0be432c82ff23521ef43e187c50f923f0c389871b20f20b7c05380ab82ae04540fa84950e8a05cc99a40a789160c34115828f018603541d582c10a2a067c0ed8173051a3c8c2f188e8806b00d48c34099804604cc04c80c105f219640f082ff0186029c0978255057e16dc7ec87bd0f861f1c30187290d8609ec7608173015e08343ef8114814f03040f08015044102660f0830b051e030c0f486a10122063c9b182391ab240c416f812f0f9e1f5410780150dd21bec0b881151c660bd409181510352054a033c305037a1a22011c17d012204cc011809901821a9403381150ba200f42b982090ada059c2ad82df032203740f24099804605f40488133063a075a011c13302fa)) (q (ReplayFast.packedGroup 6 0xa67fe8056804b18c401240278042104c0318ed5002a009c76983811da20e9438f8e14804300541c7838507163b5c7698ed11d9e015473b8021002a0e3c76b8ecf0c860e2c76883851da613b402a8e7702823a5c02b8069008d008620c81411d2d005600a8ed300563b5c01483d51da10056644801500423b442df8ed6806b19fc76b40278832050c74b402580a600942098ecf0c82009c76e84b51cd23432012c0351dae18dc76f8ed70cfe009474b84191da63b5c03683811da207bc022c1451ced009676b80250cfe0114036cdc11dae3b3c0f881d90191011604f901704b20322012c7af00563b4a00bc031004a005c0e2807300f5010674c8edc802f005c74b841900f5005e040813f00be39dc01780110d963ff400b8edd07fe01d200bc0250106208c0228ed1067a005c26b805f0b4a19243639065008201b429a4081808a3b441c4807b08323a5c01280831dae3b3c0f8864303b2405c0648ebf0102021e3c990bb1d06021609f8e7681031dfc76e86471dc101ee01280451da2017c0418ecf01020e2476b864300f50206770833d002e135c32580410eb23ff402b80610c820fe40378edc80f713b402b80479d2a011a03cc0570ece4194020406f8b4a01ba012cedf004a085203bc3fb1d523fdc025406d882610643158e97056216d2022c33d01060ca41ca803300be01143a5874f0ea641947fe86cf214e00449268edf038a13fc03690371dba0fec03ac04b0c823b3a039c4191d2e405c305406d8c960022022c33d01060ca41ca8ea91dba01143188649042a3b7a022c33d01060ca41ca8ea91dba01140e2806c80df009c2f5406d89aa14d474c8edf082e429c3ac8ffd00c20fe40139228808b3aa476e803300be00443639065214e3b7c7708045008213cc2098e5280d713cc27d8edb05763afa033c3b91db50196011801b1dae1cf4768406186b2070202bc359037101461ac832c80970d640d7404786b20d12022c3590685010e1ac906680830d641a0403b86b2148200dc371003500e61f4801a806f0ddc00d4035887a006a018c365003500ae1b1801a80530d6c00d402386f6006a010c375003500661bd811e802b0da400d400d8296053c09b809d0002043c177801500421c5c01e80050002043c827814b013a04dc3de8fd90002043c051865f090605a4393814f0bea0c0415f825503e600640fa819d03be0a84185872f09421f44341856b23160034176802302f205b2011c65f08ee12bc09a83c3012500860a7813702960afc12a809d060217d420e86850fa21cbc150819d003307cc3ce803d000a000408781f503be0c2c124856b0031007607d83990035005e1cb81d10035001e00f8017000204c400e8006802f001c1348175058609c4139800104361a949518110800f007c003800101e1001e07e820b002e001c15f80c90d4a00f484480e2802f03f41358271007a008407086a30d42422400b402181ca03f417784870f4e03d405a80e50cda053200ec03d05ea074c0af401b804e000400d807904320554004803d2112028435286a100f60204005935f00ee05940e780d08037000403540198aae477200bc0e3045a04a2000c001002e002c0138005003a006418580308033000400b8005007a00640a7818b26be06b200cc021000a00740138001002e002c00c803d0d4a01140108005004e000400b803d038a067c011814b013a006c15e93268047067c0e280d726be4a6415e8116803307140d28137032e02cc06b819f2531005e0008021004e001400e86a30d4200f400b8023005200ec00c803d038a145479d9181220a329c076818c805302cc0ee80290359008e0e29102802f07140a58017220600fa00bc1a10d4604ac06b801680330b0c0d24001804e007400086a1003200f401c8005007a028c0158128803300042c482e5003100061848021038a009c002801d004607fc0008117006a025c3528095007a4a0c1618515046607ec79d80cd22d215741234035804e008c18480050cce00da000c01d004e008c002802100820004352803d061200d2000c005007a07fc18485510dce2fdc0db800125060ed436681a31fb6426c057856b0c0a04ac1f183a6808307140a580610aee1a943768231026e00f4360851507c63cec0da859c8047007401080270046052c01e80410d4a02a2020c1df013a00f42b981c5046204dc79e851517ae3cea011c021004e001401e804126be00fc17880230ad6010c03b808902bd010e00e800526be009c01f80510d4a15dc0fd80b30dce033410e92e2804700f49af803f004647f2020c005007a009c08b804b03f50086010804101c2009c00280e500864d7c01e404381fa165407a4041808e010400e8005062a009c028849f007a015c100935f0ae6052c09b857707c6002c37383ef1f7e3ce479e80430d060ee409c875c80af0014028849f250600fc0ef80b3060e15dc00586e7030e3efc3049057076a47f48e281b1036609840c0856b047e1b34253807504490146030805100ae0772030c0a300af498c01e4051832a1bd43748d4d0aee04a2023c041004e001408b809d011e02dc2bb86ed0dae1cdc01e404183fe010467f821103560a042034041803a001418a8027001600c601886a5006f00f401ac1ff24c6028c04b87d7025100c604a8197025604dc1788e350aed0086013801d061a) (q (ReplayFast.packedGroup 5 0x4c74b805b00061ce40084003802a370476780171dae076401180131d2e016c001802d00663854768802108323b4c1be8ed5004e00641fc8ec51db2164c01d83250f21009e0ec876d0e760b1a010d12700ad005e76780151b82004c74b805b002e3b7c358821505323b4c010805706fe0e0c3b3876d1da23b543c286df0d9e00cc607851d025a493475f8e7701ee03ac074807f1c2a393402480a4804300546e08013002e3b7c10a8ed300363b4401081e721e9008698e8d7121960cca00bcecf002a370400b81c5039a3afc010803100363b4c76883dd21e1008600a8dc1002e0714013837f1da201dc0204017802a370400e80170b8200546e0837f1da201dc76e86490191005e00a8dc1004239dc032801500e214bc00a8dc100263a5c02d80171da60dfc768803300ee004476e86cb1ffa012c014c3f900dd009e00a8dc100263a5c02d8ed3083201e2010c01526a6004e00a8dc1003a00546e080211da2006c0098ed707063b5401383a51c29009e00a8dc100423b4400d80131dae0e0c76a807d0066011402587690ece40143cb80510926124400280e907c6393431683cb045615e476d402180263b5c00a8dc109ae0084013803700623b547699111077601f470a8e4d2066104c04583330d960fe47fe81be8043004c76b80151b8200840e280151b8200c487a8ed2804f004c76b80151b8200861bf801d802e3b4a009c0151b82008c28880131da20e5400e8021004e41743c990bb002a370420f805907763932013c015099900862888015003a3704011839509d2019a009c0151b82008c2888013113e39dc00b8ed306fa3b540108ebf13da3a0c01390bb09821e4c76c803b005208ea010c0151b82008c00980171da60df476a84e10a223b3c0f881d9202e3b7c2758021269200ec260823b1db200a68248ee0804300546e081d90046005c769837d1daa1e443c98ffd2176006468383f901d60cec0268e14802700546e080230a2204846808edd09860084769837d00fa3b3c0f881d9004e3afc009902d056204e476f8653144a13ac2d08afd10c241042429349082a2c443c783070b7a05741ce9170804f00546e0802309de021c9a44021802a005c6e04015802a00841c08ed3071a3b5c27680271d9e190c0144021805600540108387006900860158ed3002a00841c8804309e613ec76d8ebf03c63b3c3208edd22ce3b82022c3fd0109010e76980430eb23ff47688027002a01141fe806080573b44013801500563b4c0238029808600a43ac4043804e010c00a4047802a0084768802b07223b4c27d8ebf03c6050c035931100c500ae00a83871dae051473b80551d9d) (ReplayFast.packedGroup 4 0x2800b000e071400e8001018e02dc00f801b04d2002401e80171c46027c6d5800d003219c400a8e2b0042382c086810904e2000c265921d1c4a132402887530d9e004c0088e2101a606ac0078e088043027c6d581c50612000409f8285113e383c00181f11c4a016c29784d107f217ac037857a801b09a41398003099638943208076800f000406380b7003609a40048e23000e000c8be8193003209d4705400b8012007435080b7003e006c1348001018e388c005800d009e04140cb87a51dc9007e00486a5003b00041028565016e4b7a00dc009003e0004098801b02521a94350812b022e0bd40058309029610840fc803e8037007c00090b70261006600280c7016e38ba00bc005007a00e41f680050002031c4574015821e02fc3e6401380ba0044017802d1c15000e00a8dc1000618c40098023006e00c400d8ed71daa3b4c76885010bdd004e0098ecf002a370402e8ebf00be3b4c287805b1d2e000c31886410c763b748138ede8027000c02980151b82007400b80131dae000c0128631002a37041bf8ed1006615540088edd0d9613547fe802900c1005e0098ed70006071476786410081004e33f8003802a37040098e971d9e005c0f88003051e0a5475f90030039000e00a8dc11d9e005c76b81d90046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32465 : (runProg 6 (evenMask 217) (s32465,get4 s32465 0) p32465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h44 h64 h72 h76 h80 h88 h92 h94 h96 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32465 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4035 u72 72) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),(R Z4893 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2156,(R Z5688 u112 112),Z2156,Z2156⟩,⟨Z3020,(R Z6862 u64 64),Z3020,Z3020⟩⟩,⟨⟨Z139,(R Z4350 u112 112),Z139,Z139⟩,⟨Z1341,(R (R Z5294 u79 79) u120 120),Z1341,Z1341⟩,⟨(R u45 Z2386 45),Z5964,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3232 u64 64),Z7210,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z455,Z4564,Z455,Z455⟩,⟨(R u29 Z1566 29),Z5407,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2604 113),(R (R Z6355 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3489,Z7534,Z3489,Z3489⟩⟩,⟨⟨Z906,(R (R Z4783 u72 72) u79 79),Z906,Z906⟩,⟨Z1848,Z5525,Z1848,Z1848⟩,⟨(R u103 Z2829 103),Z6563,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3763,Z7733,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4206 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,(R (R Z5203 u79 79) u112 112),Z1140,Z1140⟩,⟨Z2229,Z5707,Z2229,Z2229⟩,⟨Z3044,(R (R Z6959 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨(R Z190 u72 72),Z4394,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1382,(R Z5310 u79 79),Z1382,Z1382⟩,⟨(R u113 Z2506 113),(R Z6026 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u96 Z3294 96),Z7315,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z512,Z4670,Z512,Z512⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5429,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2653,Z6414,Z2653,Z2653⟩,⟨Z3538,(R Z7580 u92 92),Z3538,Z3538⟩⟩,⟨⟨Z953,(R Z4807 u72 72),Z953,Z953⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5573 u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2895 49),(R Z6672 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3829,(R Z7786 u64 64),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4247 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1187,(R Z5222 u79 79),Z1187,Z1187⟩,⟨(R u44 Z2254 44),(R Z5839 u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u44 Z3068 44),Z7039,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4420,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1422,Z5337,Z1422,Z1422⟩,⟨(R u49 Z2523 49),Z6180,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3335,(R Z7490 u92 92),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z593 76),(R Z4702 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1787 u39 39),Z5466,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2708 113),(R (R Z6470 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3594,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3594,Z3594⟩⟩,⟨⟨Z986,(R Z4828 u72 72),Z986,Z986⟩,⟨(R u103 Z2015 103),Z5592,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2970,(R (R Z6794 u24 24) u88 88),Z2970,Z2970⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4301,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1292 93),(R Z5245 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2317 109),(R Z5855 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7114 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u103 Z345 103),Z4490,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1493 93),Z5362,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2556 113),Z6244,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3424,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3424,Z3424⟩⟩,⟨⟨(R Z750 u13 13),Z4727,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u44 Z1823 44),(R Z5500 u112 112),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2782 u120 120),(R Z6502 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3672,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3672,Z3672⟩⟩,⟨⟨Z1019,(R Z4862 u72 72),Z1019,Z1019⟩,⟨(R u38 Z2045 38),Z5641,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2991,(R (R Z6826 u24 24) u88 88),Z2991,Z2991⟩,(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4042 u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1091,(R (R Z4897 u72 72) u112 112),Z1091,Z1091⟩,⟨(R Z2183 u108 108),Z5692,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3029,(R (R Z6889 u24 24) u88 88),Z3029,Z3029⟩⟩,⟨⟨Z160,(R Z4356 u120 120),Z160,Z160⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5298 u79 79) u112 112),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5982 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3237,(R (R (R Z7227 u24 24) u88 88) u92 92),Z3237,Z3237⟩⟩,⟨⟨(R u14 Z476 14),Z4583,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5411 u112 112),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2614 113),Z6364,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3498,(R Z7560 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z922,(R Z4792 u72 72),Z922,Z922⟩,⟨Z1856,Z5529,Z1856,Z1856⟩,⟨(R u103 Z2833 103),Z6578,(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3773,Z7739,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4231 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5207 u79 79),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z2237 u108 108),Z5773,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3048,(R (R Z6976 u24 24) u88 88),Z3048,Z3048⟩⟩,⟨⟨(R u65 Z232 65),(R Z4401 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1401,Z5315,Z1401,Z1401⟩,⟨(R u113 Z2510 113),(R (R Z6054 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3317,Z7323,Z3317,Z3317⟩⟩,⟨⟨Z531,(R Z4680 u120 120),Z531,Z531⟩,⟨Z1712,Z5437,Z1712,Z1712⟩,⟨Z2664,Z6440,Z2664,Z2664⟩,⟨Z3566,Z7588,Z3566,Z3566⟩⟩,⟨⟨Z960,(R Z4811 u72 72),Z960,Z960⟩,⟨(R u38 Z1943 38),(R (R Z5577 u112 112) u120 120),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2933 113),(R Z6711 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3843,Z7809,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4252 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1196 u88 88),(R (R Z5230 u79 79) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R Z5843 u112 112) u120 120),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3080,(R (R Z7056 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4451 u112 112),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1439 u12 12) u32 32),Z5345,(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u49 Z2528 49),(R (R Z6188 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3352,Z7498,Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4707 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u103 Z1796 103),Z5488,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2720 113),(R (R Z6478 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3620,(R (R Z7654 u24 24) u88 88),Z3620,Z3620⟩⟩,⟨⟨Z992,(R Z4835 u72 72),Z992,Z992⟩,⟨(R u103 Z2021 103),Z5610,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2976,(R (R Z6806 u24 24) u88 88),Z2976,Z2976⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4310,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1307,(R (R Z5253 u79 79) u112 112),Z1307,Z1307⟩,⟨(R u109 Z2321 109),(R Z5859 u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7127 u64 64) u92 92),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z360,(R Z4495 u112 112),Z360,Z360⟩,⟨(R u93 Z1497 93),(R Z5378 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2576 49),(R Z6252 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3452,(R Z7517 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4732,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u44 Z1829 44),(R Z5504 u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z6524 u92 92),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,⟨Z3726,(R Z7688 u92 92),Z3726,Z3726⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z4866 u72 72),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2049,(R Z5645 u112 112),Z2049,Z2049⟩,⟨Z2995,(R Z6830 u92 92),Z2995,Z2995⟩,(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4048 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1116 u24 24),(R Z4901 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z2188 u108 108),Z5696,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3033,(R Z6931 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R Z165 u12 12),Z4364,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1362,(R Z5302 u79 79),Z1362,Z1362⟩,⟨(R u49 Z2490 49),Z5992,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3245,Z7269,Z3245,Z3245⟩⟩,⟨⟨(R u76 Z488 76),Z4651,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1592 93),Z5416,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2628,Z6396,Z2628,Z2628⟩,⟨Z3506,(R (R Z7568 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z927,(R Z4796 u72 72),Z927,Z927⟩,⟨(R Z1865 u108 108),Z5548,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2846,Z6596,Z2846,Z2846⟩,⟨Z3797,Z7745,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4236 u79 79) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1164,(R Z5212 u79 79),Z1164,Z1164⟩,⟨Z2241,(R Z5780 u112 112),Z2241,Z2241⟩,⟨Z3052,(R (R (R Z6981 u24 24) u64 64) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u14 Z249 14),(R Z4406 u120 120),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1406,Z5325,Z1406,Z1406⟩,⟨(R u113 Z2514 113),(R Z6098 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3321,(R (R Z7341 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z541 76),Z4688,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1754,Z5441,Z1754,Z1754⟩,⟨Z2674,(R (R (R Z6451 u24 24) u88 88) u92 92),Z2674,Z2674⟩,⟨Z3578,(R Z7611 u64 64),Z3578,Z3578⟩⟩,⟨⟨Z970,(R Z4816 u72 72),Z970,Z970⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z5581 u120 120),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z2946,(R Z6747 u64 64),Z2946,Z2946⟩,⟨Z3854,(R Z7847 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4266,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1200,(R Z5234 u79 79),Z1200,Z1200⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z5847 u120 120),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R (R Z3101 u92 92) u108 108),Z7085,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z303,Z4458,Z303,Z303⟩,⟨(R u29 Z1474 29),Z5349,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2532 49),Z6200,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3385,(R (R Z7502 u24 24) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R Z4716 u120 120),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1800,Z5492,Z1800,Z1800⟩,⟨Z2745,(R (R Z6486 u24 24) u88 88),Z2745,Z2745⟩,⟨Z3639,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3639,Z3639⟩⟩,⟨⟨Z999,(R Z4842 u72 72),Z999,Z999⟩,⟨(R u103 Z2026 103),Z5614,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2983,Z6815,Z2983,Z2983⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4318,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1321,(R Z5271 u79 79),Z1321,Z1321⟩,⟨(R u109 Z2325 109),(R (R Z5864 u112 112) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3195,(R Z7162 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4500 u120 120),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5397,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2586 49),Z6276,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3458,(R (R Z7521 u64 64) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4771 u72 72) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1833 44),Z5509,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2794,Z6534,Z2794,Z2794⟩,⟨Z3735,(R Z7706 u92 92),Z3735,Z3735⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z4885 u72 72) u120 120),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z2110 109),(R Z5649 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,Z6839,Z2999,Z2999⟩,(R Z4023 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4196 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1121 u24 24),(R Z5196 u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u44 Z2198 44),(R Z5700 u112 112),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3038,Z6949,Z3038,Z3038⟩⟩,⟨⟨(R u76 Z176 76),Z4372,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1370,(R (R Z5306 u79 79) u112 112),Z1370,Z1370⟩,⟨(R u49 Z2496 49),Z6012,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3260,(R Z7309 u92 92),Z3260,Z3260⟩⟩,⟨⟨(R u76 Z500 76),(R Z4659 u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5424,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2648,(R Z6406 u92 92),Z2648,Z2648⟩,⟨Z3528,(R (R Z7575 u24 24) u88 88),Z3528,Z3528⟩⟩,⟨⟨Z933,(R Z4800 u72 72),Z933,Z933⟩,⟨(R Z1870 u108 108),Z5569,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6627 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3820,(R Z7767 u64 64),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4242 u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1171 u24 24),(R (R Z5218 u79 79) u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u44 Z2247 44),(R Z5784 u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3061,(R (R Z6991 u64 64) u92 92),Z3061,Z3061⟩⟩,⟨⟨(R u38 Z263 38),Z4412,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1410 u92 92),Z5330,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2518 113),Z6136,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3326,(R Z7369 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4696 u112 112) u120 120),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1762,(R Z5449 u112 112),Z1762,Z1762⟩,⟨Z2678,(R (R Z6458 u24 24) u88 88),Z2678,Z2678⟩,⟨Z3586,(R (R (R Z7635 u24 24) u88 88) u92 92),Z3586,Z3586⟩⟩,⟨⟨Z981,(R (R Z4822 u72 72) u120 120),Z981,Z981⟩,⟨(R u103 Z2009 103),Z5585,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2962,(R Z6753 u92 92),Z2962,Z2962⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4292,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1267 29),(R Z5241 u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2313 109),Z5851,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7107 u24 24) u88 88) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z314,Z4467,Z314,Z314⟩,⟨(R u93 Z1489 93),Z5356,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2552 113),Z6228,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3399,(R (R Z7507 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4722,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1818,Z5496,Z1818,Z1818⟩,⟨(R u38 Z2754 38),(R Z6494 u92 92),(R u38 Z2754 38),(R u38 Z2754 38)⟩,⟨Z3647,(R (R Z7680 u24 24) u88 88),Z3647,Z3647⟩⟩,⟨⟨Z1009,(R Z4846 u72 72),Z1009,Z1009⟩,⟨Z2030,(R Z5634 u120 120),Z2030,Z2030⟩,⟨Z2987,(R (R Z6820 u24 24) u88 88),Z2987,Z2987⟩,(R (R Z3982 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4341,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1328,(R Z5275 u79 79),Z1328,Z1328⟩,⟨(R (R (R Z2381 u78 78) u102 102) u112 112),(R Z5868 u112 112),(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R (R Z2381 u78 78) u102 102) u112 112)⟩,⟨(R Z3207 u94 94),(R Z7204 u92 92),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u1 Z408 1),Z4507,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5403 u112 112),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2590 49),(R Z6292 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3464,Z7528,Z3464,Z3464⟩⟩,⟨⟨Z896,(R (R (R Z4779 u72 72) u79 79) u112 112),Z896,Z896⟩,⟨Z1837,(R Z5517 u120 120),Z1837,Z1837⟩,⟨(R Z2810 u39 39),Z6548,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3758,(R Z7721 u92 92),Z3758,Z3758⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4889 u72 72) u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2136,Z5666,Z2136,Z2136⟩,⟨Z3011,Z6848,Z3011,Z3011⟩,(R (R Z4029 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4036 u72 72) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4894 u72 72) u112 112) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2170,(R Z5689 u120 120),Z2170,Z2170⟩,⟨Z3023,(R Z6873 u64 64),Z3023,Z3023⟩⟩,⟨⟨Z141,(R Z4351 u112 112),Z141,Z141⟩,⟨Z1342,(R Z5295 u79 79),Z1342,Z1342⟩,⟨(R u45 Z2394 45),Z5974,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3233 u64 64),Z7213,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z459,Z4568,Z459,Z459⟩,⟨(R u29 Z1567 29),(R (R Z5408 u112 112) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2605 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3493,(R Z7538 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z907,(R Z4785 u72 72),Z907,Z907⟩,⟨Z1850,Z5526,Z1850,Z1850⟩,⟨(R u103 Z2830 103),Z6564,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3764,Z7735,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4214 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5204 u79 79) u120 120),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2232,Z5768,Z2232,Z2232⟩,⟨Z3045,(R (R (R Z6971 u24 24) u88 88) u92 92),Z3045,Z3045⟩⟩,⟨⟨(R u1 Z195 1),Z4396,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1383,(R Z5311 u79 79),Z1383,Z1383⟩,⟨(R u113 Z2507 113),Z6035,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u96 Z3297 96),Z7317,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨Z524,Z4671,Z524,Z524⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5430,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2654,Z6416,Z2654,Z2654⟩,⟨Z3540,(R Z7582 u92 92),Z3540,Z3540⟩⟩,⟨⟨Z954,(R (R Z4808 u72 72) u112 112),Z954,Z954⟩,⟨(R u38 Z1936 38),Z5574,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2916,Z6680,Z2916,Z2916⟩,⟨Z3830,Z7805,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4248 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1190,(R Z5223 u79 79),Z1190,Z1190⟩,⟨(R u44 Z2256 44),Z5840,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u44 Z3072 44),(R (R Z7041 u24 24) u88 88),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4422,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1428,Z5338,Z1428,Z1428⟩,⟨(R u49 Z2524 49),Z6182,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3337,Z7491,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4703 u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1788 u39 39),(R Z5468 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2713 113),(R (R Z6472 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3595,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z3595,Z3595⟩⟩,⟨⟨Z988,(R Z4831 u72 72),Z988,Z988⟩,⟨(R u103 Z2016 103),(R Z5593 u112 112),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2972,Z6796,Z2972,Z2972⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4302,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1293 93),(R Z5246 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2318 109),(R Z5856 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7115 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4492,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1494 93),Z5375,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2557 113),(R (R Z6246 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3427,(R Z7512 u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4728,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u44 Z1826 44),(R Z5501 u112 112),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6512 u92 92),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,⟨Z3675,(R (R Z7685 u24 24) u88 88),Z3675,Z3675⟩⟩,⟨⟨Z1025,(R (R Z4863 u72 72) u112 112),Z1025,Z1025⟩,⟨(R u38 Z2046 38),Z5642,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2992,(R (R Z6827 u24 24) u88 88),Z2992,Z2992⟩,(R Z3994 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4044 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R (R Z4898 u72 72) u120 120),Z1095,Z1095⟩,⟨(R Z2184 u108 108),(R Z5693 u112 112),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3030,(R (R Z6905 u24 24) u88 88),Z3030,Z3030⟩⟩,⟨⟨(R Z162 u12 12),Z4358,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5299 u79 79) u120 120),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2420 109),(R (R Z5984 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3242,Z7249,Z3242,Z3242⟩⟩,⟨⟨(R u14 Z477 14),Z4587,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5413 u120 120),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2615 113),Z6366,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3500,Z7564,Z3500,Z3500⟩⟩,⟨⟨Z923,(R Z4793 u72 72),Z923,Z923⟩,⟨Z1857,Z5530,Z1857,Z1857⟩,⟨(R Z2835 u120 120),Z6580,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3774,(R Z7740 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4233 u79 79) u112 112),Z35,Z35⟩,⟨Z1148,(R Z5208 u79 79),Z1148,Z1148⟩,⟨(R Z2238 u108 108),(R Z5775 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3049,(R (R Z6977 u24 24) u88 88),Z3049,Z3049⟩⟩,⟨⟨(R u65 Z233 65),(R Z4402 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1402,Z5317,Z1402,Z1402⟩,⟨(R u113 Z2511 113),(R (R Z6055 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3318,(R (R (R Z7332 u24 24) u88 88) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R Z534 u12 12),Z4683,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u38 Z1723 38),(R Z5438 u112 112),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2668,Z6444,Z2668,Z2668⟩,⟨Z3572,(R Z7596 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z967,(R Z4812 u72 72),Z967,Z967⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z5578 u112 112),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u113 Z2934 113),(R (R Z6719 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3847,(R Z7811 u64 64),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4254,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1197 u88 88),(R (R Z5231 u79 79) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z5844 u112 112),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3083,Z7082,Z3083,Z3083⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z4452 u112 112),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u29 Z1468 29),Z5346,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2529 49),(R Z6190 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3355,Z7499,Z3355,Z3355⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4708 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u103 Z1797 103),(R Z5489 u112 112),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2731,(R (R Z6480 u24 24) u88 88),Z2731,Z2731⟩,⟨Z3632,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3632,Z3632⟩⟩,⟨⟨Z993,(R Z4836 u72 72),Z993,Z993⟩,⟨(R u103 Z2022 103),Z5611,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2978,Z6808,Z2978,Z2978⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4312,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1309,(R (R Z5254 u79 79) u120 120),Z1309,Z1309⟩,⟨(R u109 Z2322 109),Z5861,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3180 u64 64),Z7129,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z366,(R Z4496 u112 112),Z366,Z366⟩,⟨(R u93 Z1498 93),Z5379,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2577 49),Z6256,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3454,(R Z7518 u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4768 u72 72) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1830,(R Z5505 u120 120),Z1830,Z1830⟩,⟨Z2787,(R Z6526 u92 92),Z2787,Z2787⟩,⟨Z3729,(R (R Z7696 u64 64) u92 92),Z3729,Z3729⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4867 u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2050,(R Z5646 u112 112),Z2050,Z2050⟩,⟨Z2996,(R Z6831 u92 92),Z2996,Z2996⟩,(R Z4011 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4190 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1117 u24 24),(R Z4902 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2189,Z5697,Z2189,Z2189⟩,⟨Z3034,Z6946,Z3034,Z3034⟩⟩,⟨⟨(R Z166 u12 12),Z4366,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1363,(R (R (R Z5303 u79 79) u112 112) u120 120),Z1363,Z1363⟩,⟨(R u49 Z2491 49),Z5996,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3246,(R Z7271 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u76 Z489 76),Z4652,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1594 93),Z5417,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2645,(R Z6399 u64 64),Z2645,Z2645⟩,⟨Z3510,(R (R Z7569 u24 24) u88 88),Z3510,Z3510⟩⟩,⟨⟨Z930,(R Z4797 u72 72),Z930,Z930⟩,⟨(R Z1866 u108 108),Z5566,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2852,(R Z6599 u64 64),Z2852,Z2852⟩,⟨Z3799,(R Z7747 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4238 u79 79) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,(R Z5215 u79 79),Z1167,Z1167⟩,⟨(R u44 Z2243 44),(R Z5781 u112 112),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u44 Z3055 44),(R Z6982 u92 92),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u14 Z258 14),(R Z4407 u120 120),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1407 u92 92),Z5326,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2515 113),(R (R Z6122 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3323,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z542 76),Z4691,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1759 u102 102),Z5442,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2675 u120 120),(R (R (R Z6452 u24 24) u88 88) u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3581,(R Z7622 u64 64),Z3581,Z3581⟩⟩,⟨⟨Z971,(R Z4819 u72 72),Z971,Z971⟩,⟨(R u103 Z2004 103),(R Z5582 u120 120),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2953,Z6750,Z2953,Z2953⟩,⟨Z3857,(R Z7851 u64 64),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4276,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,(R Z5235 u79 79),Z1254,Z1254⟩,⟨(R u45 Z2303 45),(R Z5848 u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3102 u92 92) u108 108),Z7086,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z305,Z4462,Z305,Z305⟩,⟨(R u29 Z1476 29),Z5350,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2549 113),Z6212,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3392,(R (R Z7503 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z4718 u120 120),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u103 Z1808 103),Z5493,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u38 Z2748 38),(R (R Z6488 u24 24) u88 88),(R u38 Z2748 38),(R u38 Z2748 38)⟩,⟨Z3641,(R (R Z7674 u24 24) u88 88),Z3641,Z3641⟩⟩,⟨⟨Z1003,(R Z4843 u72 72),Z1003,Z1003⟩,⟨(R u103 Z2027 103),Z5615,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2984,(R Z6817 u64 64),Z2984,Z2984⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4322,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1322,(R (R Z5272 u79 79) u112 112),Z1322,Z1322⟩,⟨(R u109 Z2326 109),(R (R Z5865 u112 112) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3198,Z7174,Z3198,Z3198⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4502,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1507 29),(R Z5398 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2587 49),Z6284,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3460,Z7522,Z3460,Z3460⟩⟩,⟨⟨Z883,(R (R Z4774 u72 72) u79 79),Z883,Z883⟩,⟨Z1834,Z5514,Z1834,Z1834⟩,⟨Z2796,Z6536,Z2796,Z2796⟩,⟨Z3739,(R Z7709 u92 92),Z3739,Z3739⟩⟩,⟨⟨Z1042,(R Z4886 u72 72),Z1042,Z1042⟩,⟨(R u109 Z2116 109),Z5651,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3005,Z6840,Z3005,Z3005⟩,(R Z4024 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4198 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1127,(R Z5198 u79 79),Z1127,Z1127⟩,⟨(R u44 Z2199 44),(R Z5701 u112 112),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3041,Z6950,Z3041,Z3041⟩⟩,⟨⟨(R u76 Z181 76),Z4374,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1374,(R (R Z5307 u79 79) u120 120),Z1374,Z1374⟩,⟨(R u49 Z2497 49),Z6016,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3261,Z7310,Z3261,Z3261⟩⟩,⟨⟨(R u76 Z501 76),(R Z4660 u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5425,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2649,(R Z6408 u92 92),Z2649,Z2649⟩,⟨Z3531,(R (R Z7576 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨Z934,(R Z4801 u72 72),Z934,Z934⟩,⟨Z1871,Z5570,Z1871,Z1871⟩,⟨(R (R Z2865 u24 24) u64 64),Z6660,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,⟨Z3823,Z7770,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4243 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1172 u24 24),(R Z5219 u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z2248 44),(R Z5785 u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3062 44),(R Z7015 u64 64),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u14 Z264 14),Z4414,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1411 u92 92),Z5333,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2519 113),(R Z6166 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3327,Z7374,Z3327,Z3327⟩⟩,⟨⟨Z554,(R Z4699 u112 112),Z554,Z554⟩,⟨(R Z1763 u102 102),(R Z5450 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2679 u120 120),(R (R Z6460 u24 24) u88 88),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3587,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3587,Z3587⟩⟩,⟨⟨Z983,(R Z4823 u72 72),Z983,Z983⟩,⟨(R u103 Z2010 103),Z5586,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2964,Z6766,Z2964,Z2964⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4294 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),(R (R Z5242 u79 79) u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2314 109),Z5852,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7109 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z317,Z4468,Z317,Z317⟩,⟨(R u93 Z1490 93),(R Z5358 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2553 113),Z6238,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3413,(R (R Z7508 u24 24) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4723,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u44 Z1820 44),Z5497,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2769,(R Z6496 u92 92),Z2769,Z2769⟩,⟨Z3649,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3649,Z3649⟩⟩,⟨⟨(R Z1011 u24 24),(R Z4847 u72 72),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u38 Z2041 38),Z5637,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2988,(R (R Z6821 u24 24) u88 88),Z2988,Z2988⟩,(R (R Z3983 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4342,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1329,(R Z5276 u79 79),Z1329,Z1329⟩,⟨Z2382,(R Z5869 u120 120),Z2382,Z2382⟩,⟨(R Z3208 u94 94),Z7205,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u65 Z440 65),Z4510,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1553,(R Z5404 u120 120),Z1553,Z1553⟩,⟨(R u49 Z2591 49),Z6350,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3465,Z7529,Z3465,Z3465⟩⟩,⟨⟨Z900,(R (R (R Z4780 u72 72) u79 79) u120 120),Z900,Z900⟩,⟨(R u44 Z1838 44),Z5518,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2812 u39 39),Z6552,(R Z2812 u39 39),(R Z2812 u39 39)⟩,⟨Z3759,(R (R Z7722 u64 64) u92 92),Z3759,Z3759⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4890 u72 72) u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z2150 44),(R Z5667 u112 112),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3015,Z6850,Z3015,Z3015⟩,(R (R Z4030 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4038 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1082 93),(R (R Z4895 u72 72) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2179,Z5690,Z2179,Z2179⟩,⟨Z3026,(R Z6882 u64 64),Z3026,Z3026⟩⟩,⟨⟨Z147,(R Z4352 u112 112),Z147,Z147⟩,⟨Z1353,(R Z5296 u79 79),Z1353,Z1353⟩,⟨(R u45 Z2395 45),Z5976,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3234 u64 64),(R (R Z7215 u24 24) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4576 u120 120),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1568 29),(R Z5409 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2612 113),(R Z6360 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3495,Z7555,Z3495,Z3495⟩⟩,⟨⟨Z920,(R Z4787 u72 72),Z920,Z920⟩,⟨Z1851,(R Z5527 u112 112),Z1851,Z1851⟩,⟨Z2831,(R Z6567 u64 64),Z2831,Z2831⟩,⟨Z3765,Z7736,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4216 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5205 u79 79),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2235,(R Z5770 u120 120),Z2235,Z2235⟩,⟨Z3046,(R (R Z6972 u24 24) u88 88),Z3046,Z3046⟩⟩,⟨⟨(R u65 Z221 65),Z4397,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1386,(R Z5312 u79 79),Z1386,Z1386⟩,⟨(R u113 Z2508 113),Z6046,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u96 Z3303 96),Z7318,(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨Z525,Z4672,Z525,Z525⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5433,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2662,Z6428,Z2662,Z2662⟩,⟨Z3542,(R Z7585 u92 92),Z3542,Z3542⟩⟩,⟨⟨Z957,(R (R Z4809 u72 72) u120 120),Z957,Z957⟩,⟨(R u38 Z1937 38),Z5575,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2921 113),Z6696,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3832,Z7806,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4250 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,(R Z5228 u79 79),Z1193,Z1193⟩,⟨(R u44 Z2259 44),Z5841,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R Z3074 u64 64),Z7045,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4442,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1437 u12 12),Z5339,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2525 49),Z6184,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3341,Z7492,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4704 u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1789,Z5470,Z1789,Z1789⟩,⟨(R u113 Z2714 113),(R (R Z6474 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3596,(R (R Z7644 u24 24) u88 88),Z3596,Z3596⟩⟩,⟨⟨Z989,(R (R Z4833 u72 72) u112 112),Z989,Z989⟩,⟨(R u103 Z2019 103),(R Z5594 u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2973,Z6803,Z2973,Z2973⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4306,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1299 93),(R Z5248 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2319 109),(R Z5857 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7116 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z354,(R Z4493 u112 112),Z354,Z354⟩,⟨(R u93 Z1495 93),Z5376,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2558 113),(R (R Z6248 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3430,(R Z7513 u92 92),Z3430,Z3430⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4730,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u44 Z1827 44),(R Z5502 u112 112),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z6516 u92 92),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,⟨Z3677,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3677,Z3677⟩⟩,⟨⟨Z1031,(R (R Z4864 u72 72) u120 120),Z1031,Z1031⟩,⟨Z2047,(R (R Z5643 u112 112) u120 120),Z2047,Z2047⟩,⟨Z2993,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2993,Z2993⟩,(R Z3996 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4046 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1101,(R (R Z4899 u72 72) u120 120),Z1101,Z1101⟩,⟨(R Z2185 u108 108),(R Z5694 u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3031,Z6918,Z3031,Z3031⟩⟩,⟨⟨(R Z163 u12 12),Z4360,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5300 u79 79),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5988 u92 92),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3243,(R Z7256 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u14 Z478 14),Z4588,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5414 u120 120),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2616 113),Z6368,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3503,(R Z7565 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z924,(R (R Z4794 u72 72) u112 112),Z924,Z924⟩,⟨Z1860,Z5531,Z1860,Z1860⟩,⟨Z2841,Z6584,Z2841,Z2841⟩,⟨Z3793,Z7742,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4234 u79 79) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1160,(R Z5209 u79 79),Z1160,Z1160⟩,⟨(R Z2239 u108 108),Z5776,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3050,(R (R Z6978 u24 24) u88 88),Z3050,Z3050⟩⟩,⟨⟨Z244,(R Z4403 u112 112),Z244,Z244⟩,⟨Z1403,(R Z5322 u112 112),Z1403,Z1403⟩,⟨(R u113 Z2512 113),(R (R Z6056 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3319,(R (R Z7337 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R Z536 u12 12),Z4684,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1736,(R Z5439 u120 120),Z1736,Z1736⟩,⟨Z2669,(R Z6447 u64 64),Z2669,Z2669⟩,⟨Z3574,(R Z7604 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z968,(R Z4813 u72 72),Z968,Z968⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z5579 u112 112),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u113 Z2939 113),(R Z6730 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3848,Z7815,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4258,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1198 u88 88),(R Z5232 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z5845 u112 112),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3089,(R (R Z7083 u24 24) u88 88),Z3089,Z3089⟩⟩,⟨⟨Z300,(R Z4454 u120 120),Z300,Z300⟩,⟨(R u29 Z1470 29),(R Z5347 u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2530 49),(R Z6192 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3357,(R Z7500 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4712 u120 120),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u103 Z1798 103),(R Z5490 u120 120),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2734,(R (R Z6482 u24 24) u88 88),Z2734,Z2734⟩,⟨Z3633,(R (R Z7661 u24 24) u88 88),Z3633,Z3633⟩⟩,⟨⟨Z997,(R Z4837 u72 72),Z997,Z997⟩,⟨(R u103 Z2024 103),(R Z5612 u112 112),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2979,Z6809,Z2979,Z2979⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4314,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1316,(R Z5255 u79 79),Z1316,Z1316⟩,⟨(R u109 Z2323 109),Z5862,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7146,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4498 u120 120),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5380,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u49 Z2578 49),Z6260,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3455,(R Z7519 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4769 u72 72) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1831,Z5506,Z1831,Z1831⟩,⟨Z2789,(R Z6528 u92 92),Z2789,Z2789⟩,⟨Z3732,(R Z7699 u92 92),Z3732,Z3732⟩⟩,⟨⟨(R Z1039 u92 92),(R Z4883 u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R (R (R Z2082 u72 72) u102 102) u112 112) u120 120),(R Z5647 u120 120),(R (R (R (R Z2082 u72 72) u102 102) u112 112) u120 120),(R (R (R (R Z2082 u72 72) u102 102) u112 112) u120 120)⟩,⟨Z2997,(R Z6836 u92 92),Z2997,Z2997⟩,(R Z4012 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4192 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1118 u24 24),(R Z4903 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 Z2192 44),(R (R Z5698 u112 112) u120 120),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3035,(R (R Z6947 u24 24) u88 88),Z3035,Z3035⟩⟩,⟨⟨(R Z167 u12 12),Z4368,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1368,(R (R Z5304 u79 79) u112 112),Z1368,Z1368⟩,⟨(R u49 Z2492 49),Z6000,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3258,Z7307,Z3258,Z3258⟩⟩,⟨⟨Z495,(R Z4654 u112 112),Z495,Z495⟩,⟨(R u96 (R u80 Z1642 80) 96),Z5418,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨Z2646,(R (R Z6402 u24 24) u88 88),Z2646,Z2646⟩,⟨Z3525,(R (R Z7570 u24 24) u88 88),Z3525,Z3525⟩⟩,⟨⟨Z931,(R Z4798 u72 72),Z931,Z931⟩,⟨(R Z1868 u108 108),(R Z5567 u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2861 u64 64),(R Z6600 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3800,(R Z7758 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4239 u79 79) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1169 u24 24),(R Z5216 u79 79),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z2244 44),(R Z5782 u112 112),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3056,(R Z6987 u92 92),Z3056,Z3056⟩⟩,⟨⟨(R u14 Z261 14),(R Z4408 u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1408 u92 92),Z5327,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2516 113),(R (R Z6124 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3324,Z7354,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z546 76),Z4692,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1760 u102 102),Z5447,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2676 u120 120),(R (R Z6454 u24 24) u88 88),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3582,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3582,Z3582⟩⟩,⟨⟨Z979,(R Z4820 u72 72),Z979,Z979⟩,⟨(R u103 Z2006 103),(R Z5583 u120 120),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2958,Z6751,Z2958,Z2958⟩,Z3860⟩⟩,⟨⟨⟨Z87,Z4285,Z87,Z87⟩,⟨(R u29 Z1255 29),(R Z5237 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2304 45),(R Z5849 u120 120),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R Z3103 u92 92) u108 108),Z7089,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z306,Z4463,Z306,Z306⟩,⟨(R u29 Z1477 29),Z5351,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2550 113),Z6216,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3393,(R (R Z7504 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R Z4719 u120 120),(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u103 Z1809 103),(R Z5494 u112 112),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2749,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2749,Z2749⟩,⟨Z3642,(R (R Z7676 u24 24) u88 88),Z3642,Z3642⟩⟩,⟨⟨Z1004,(R (R Z4844 u72 72) u112 112),Z1004,Z1004⟩,⟨(R u103 Z2028 103),Z5616,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2985,(R (R (R Z6818 u24 24) u88 88) u92 92),Z2985,Z2985⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4324,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1323,(R (R Z5273 u79 79) u120 120),Z1323,Z1323⟩,⟨(R u109 Z2328 109),(R Z5866 u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3201,Z7202,Z3201,Z3201⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4504,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5399 u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2588 49),Z6286,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3462,Z7525,Z3462,Z3462⟩⟩,⟨⟨Z894,(R (R Z4777 u72 72) u79 79),Z894,Z894⟩,⟨(R u44 Z1835 44),Z5515,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2802,Z6540,Z2802,Z2802⟩,⟨Z3741,(R Z7710 u92 92),Z3741,Z3741⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4887 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2121 109),Z5652,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3006,Z6842,Z3006,Z3006⟩,(R Z4027 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4200 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1128,(R Z5201 u79 79),Z1128,Z1128⟩,⟨Z2208,(R Z5702 u120 120),Z2208,Z2208⟩,⟨Z3042,Z6957,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z182 76),Z4382,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1376,(R (R Z5308 u79 79) u120 120),Z1376,Z1376⟩,⟨(R u49 Z2502 49),Z6020,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3263,Z7311,Z3263,Z3263⟩⟩,⟨⟨Z505,Z4663,Z505,Z505⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5426 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2651,Z6410,Z2651,Z2651⟩,⟨Z3533,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3533,Z3533⟩⟩,⟨⟨Z936,(R Z4803 u72 72),Z936,Z936⟩,⟨(R u45 (R u38 Z1879 38) 45),Z5571,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6664,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3826,Z7771,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4244 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1173 u24 24),(R Z5220 u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 Z2250 44),Z5786,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u44 Z3066 44),Z7024,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z4416,(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨Z1415,(R Z5335 u112 112),Z1415,Z1415⟩,⟨(R u113 Z2521 113),Z6172,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3328,(R Z7376 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z564 u79 79),(R Z4700 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1765,Z5451,Z1765,Z1765⟩,⟨(R Z2680 u120 120),(R (R Z6462 u24 24) u88 88),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3589,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3589,Z3589⟩⟩,⟨⟨Z984,(R Z4824 u72 72),Z984,Z984⟩,⟨(R u103 Z2011 103),Z5588,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2965,(R (R Z6767 u24 24) u88 88),Z2965,Z2965⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4296 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),(R (R Z5243 u79 79) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2315 109),(R (R Z5853 u112 112) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7110 u24 24) u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z323 u39 39),Z4476,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1491 93),(R Z5359 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2554 113),Z6240,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3417,(R (R Z7509 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4724,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1821,Z5498,Z1821,Z1821⟩,⟨Z2778,(R Z6498 u92 92),Z2778,Z2778⟩,⟨Z3651,(R (R Z7682 u24 24) u88 88),Z3651,Z3651⟩⟩,⟨⟨(R Z1015 u24 24),(R Z4848 u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u38 Z2042 38),(R Z5638 u112 112),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2989,(R (R Z6823 u24 24) u88 88),Z2989,Z2989⟩,(R (R Z3984 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4345,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1330,(R Z5292 u79 79),Z1330,Z1330⟩,⟨(R u45 Z2383 45),(R Z5870 u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3209 u94 94),Z7206,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u65 Z441 65),Z4512,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1564 29),Z5405,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2602 113),Z6352,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3467,(R Z7530 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z901,(R (R Z4781 u72 72) u79 79),Z901,Z901⟩,⟨Z1845,Z5519,Z1845,Z1845⟩,⟨(R u103 Z2827 103),Z6556,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3761,(R (R Z7726 u64 64) u92 92),Z3761,Z3761⟩⟩,⟨⟨Z1065,(R Z4891 u72 72),Z1065,Z1065⟩,⟨(R u44 Z2151 44),(R Z5668 u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3017,(R Z6855 u64 64),Z3017,Z3017⟩,(R (R Z4031 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4039 u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1083 93),(R (R Z4896 u72 72) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2182,Z5691,Z2182,Z2182⟩,⟨Z3028,Z6887,Z3028,Z3028⟩⟩,⟨⟨Z153,(R Z4354 u120 120),Z153,Z153⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5297 u79 79),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2398 45),Z5980,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3235 u64 64),(R Z7216 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u14 Z466 14),Z4579,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1569 29),(R Z5410 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2613 113),Z6362,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3496,(R Z7556 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z921,(R Z4789 u72 72),Z921,Z921⟩,⟨Z1854,(R Z5528 u120 120),Z1854,Z1854⟩,⟨(R u103 Z2832 103),(R Z6568 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3767,Z7738,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4227 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5206 u79 79),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z2236 u108 108),Z5772,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3047,(R (R Z6974 u24 24) u88 88),Z3047,Z3047⟩⟩,⟨⟨(R u65 Z227 65),Z4400,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1400,Z5314,Z1400,Z1400⟩,⟨(R u113 Z2509 113),Z6050,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3311 u112 112) u120 120),(R (R Z7320 u24 24) u88 88),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z529,(R Z4676 u112 112),Z529,Z529⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5436,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2663,Z6436,Z2663,Z2663⟩,⟨Z3563,(R (R Z7587 u64 64) u92 92),Z3563,Z3563⟩⟩,⟨⟨Z959,(R Z4810 u72 72),Z959,Z959⟩,⟨(R u38 Z1940 38),Z5576,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2928 113),(R Z6708 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3840,(R Z7807 u64 64),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4251 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1195 u88 88),(R Z5229 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u44 Z2263 44),Z5842,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3079,Z7054,Z3079,Z3079⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4450 u112 112),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1438 u12 12) u32 32),Z5342,(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨(R u49 Z2526 49),(R (R Z6186 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3351,Z7495,Z3351,Z3351⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4706 u112 112),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z1791 u39 39),Z5471,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2719 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3613,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3613,Z3613⟩⟩,⟨⟨Z991,(R (R Z4834 u72 72) u120 120),Z991,Z991⟩,⟨(R u103 Z2020 103),Z5597,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2975,(R Z6805 u64 64),Z2975,Z2975⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4308,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1304,(R Z5252 u79 79),Z1304,Z1304⟩,⟨(R u109 Z2320 109),(R Z5858 u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z357,(R Z4494 u112 112),Z357,Z357⟩,⟨(R u93 Z1496 93),(R Z5377 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2575,(R Z6250 u92 92),Z2575,Z2575⟩,⟨Z3451,(R Z7516 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4731,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1828,(R Z5503 u120 120),Z1828,Z1828⟩,⟨(R Z2785 u102 102),(R Z6520 u92 92),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3725,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3725,Z3725⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z4865 u72 72),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2048,(R Z5644 u112 112),Z2048,Z2048⟩,⟨Z2994,(R Z6829 u92 92),Z2994,Z2994⟩,(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4047 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R (R Z4900 u72 72) u120 120),Z1114,Z1114⟩,⟨(R Z2186 u108 108),Z5695,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3032,(R (R Z6920 u24 24) u88 88),Z3032,Z3032⟩⟩,⟨⟨Z164,Z4362,Z164,Z164⟩,⟨Z1360,(R Z5301 u79 79),Z1360,Z1360⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5990,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3244,(R Z7264 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R Z483 u12 12),Z4650,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1590 93),Z5415,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2617 113),Z6392,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3505,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3505,Z3505⟩⟩,⟨⟨Z926,(R (R Z4795 u72 72) u120 120),Z926,Z926⟩,⟨Z1863,(R Z5546 u112 112),Z1863,Z1863⟩,⟨Z2843,Z6592,Z2843,Z2843⟩,⟨Z3794,Z7743,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4235 u79 79) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1161,(R Z5210 u79 79),Z1161,Z1161⟩,⟨(R Z2240 u108 108),Z5777,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3051,(R (R Z6979 u24 24) u88 88),Z3051,Z3051⟩⟩,⟨⟨Z247,(R Z4404 u112 112),Z247,Z247⟩,⟨Z1404,Z5324,Z1404,Z1404⟩,⟨(R u113 Z2513 113),(R Z6058 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3320,(R (R Z7339 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z538,Z4687,Z538,Z538⟩,⟨Z1752,Z5440,Z1752,Z1752⟩,⟨Z2670,(R (R (R Z6450 u24 24) u88 88) u92 92),Z2670,Z2670⟩,⟨Z3575,Z7606,Z3575,Z3575⟩⟩,⟨⟨Z969,(R Z4814 u72 72),Z969,Z969⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z5580 u112 112),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨Z2942,(R (R Z6736 u24 24) u88 88),Z2942,Z2942⟩,⟨Z3852,(R Z7816 u64 64),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4262,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1199 u88 88),(R Z5233 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z5846 u112 112),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R Z3100 u92 92),(R Z7084 u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z302,(R Z4456 u120 120),Z302,Z302⟩,⟨(R u29 Z1472 29),(R Z5348 u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2531 49),Z6196,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3359,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R Z4715 u120 120),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1799,Z5491,Z1799,Z1799⟩,⟨(R u38 Z2742 38),(R (R Z6484 u24 24) u88 88),(R u38 Z2742 38),(R u38 Z2742 38)⟩,⟨Z3637,(R (R Z7662 u24 24) u88 88),Z3637,Z3637⟩⟩,⟨⟨Z998,(R Z4839 u72 72),Z998,Z998⟩,⟨(R u103 Z2025 103),(R Z5613 u120 120),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2982,Z6810,Z2982,Z2982⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4316,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1317,(R Z5256 u79 79),Z1317,Z1317⟩,⟨(R u109 Z2324 109),(R (R Z5863 u112 112) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7160,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4499 u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1505 29),Z5381,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2579 49),Z6272,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3456,(R Z7520 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4770 u72 72) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u44 Z1832 44),Z5508,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2792,(R (R Z6531 u64 64) u92 92),Z2792,Z2792⟩,⟨Z3733,(R (R Z7704 u64 64) u92 92),Z3733,Z3733⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R Z4884 u72 72) u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u45 Z2095 45),(R Z5648 u120 120),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2998,(R (R Z6838 u64 64) u92 92),Z2998,Z2998⟩,(R Z4022 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4194 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1119 u24 24),(R Z5194 u79 79),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z2197 44),(R Z5699 u112 112),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3037,(R Z6948 u92 92),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z175 76),Z4370,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1369,(R (R Z5305 u79 79) u112 112),Z1369,Z1369⟩,⟨(R u49 Z2494 49),Z6008,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3259,(R (R Z7308 u24 24) u88 88),Z3259,Z3259⟩⟩,⟨⟨(R u76 Z499 76),(R Z4656 u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),Z5421,(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96),(R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96)⟩,⟨Z2647,(R (R Z6404 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3527,(R (R Z7572 u24 24) u88 88),Z3527,Z3527⟩⟩,⟨⟨Z932,(R Z4799 u72 72),Z932,Z932⟩,⟨(R Z1869 u108 108),(R Z5568 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2863 u24 24),(R Z6626 u64 64),(R Z2863 u24 24),(R Z2863 u24 24)⟩,⟨Z3818,(R Z7762 u64 64),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4240 u79 79) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1170 u24 24),(R (R Z5217 u79 79) u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u44 Z2245 44),(R Z5783 u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u44 Z3060 44),(R Z6989 u92 92),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z4410,(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨(R Z1409 u92 92),Z5328,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2517 113),(R Z6126 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3325,(R Z7361 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4694 u112 112) u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1761 u102 102),Z5448,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2677 u120 120),(R (R Z6456 u24 24) u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3585,(R (R (R Z7634 u24 24) u88 88) u92 92),Z3585,Z3585⟩⟩,⟨⟨Z980,(R (R Z4821 u72 72) u112 112),Z980,Z980⟩,⟨(R u103 Z2007 103),Z5584,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2959,(R (R Z6752 u24 24) u88 88),Z2959,Z2959⟩,Z3861⟩⟩,⟨⟨⟨Z88,Z4288,Z88,Z88⟩,⟨(R u29 Z1266 29),(R Z5240 u79 79),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z5850,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨(R (R Z3104 u92 92) u108 108),(R (R Z7095 u24 24) u88 88),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z308,Z4466,Z308,Z308⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5353,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2551 113),Z6224,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3395,(R (R Z7506 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z741,(R Z4720 u120 120),Z741,Z741⟩,⟨Z1815,(R Z5495 u120 120),Z1815,Z1815⟩,⟨(R u38 Z2750 38),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u38 Z2750 38),(R u38 Z2750 38)⟩,⟨Z3644,(R (R Z7678 u24 24) u88 88),Z3644,Z3644⟩⟩,⟨⟨Z1005,(R (R Z4845 u72 72) u120 120),Z1005,Z1005⟩,⟨(R u103 Z2029 103),(R Z5633 u112 112),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2986,(R (R Z6819 u24 24) u88 88),Z2986,Z2986⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4332,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1327,(R Z5274 u79 79),Z1327,Z1327⟩,⟨(R u109 Z2361 109),(R Z5867 u112 112),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3206 u94 94),(R (R Z7203 u24 24) u88 88),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z406,Z4506,Z406,Z406⟩,⟨(R u29 Z1509 29),Z5401,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2589 49),Z6288,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3463,Z7527,Z3463,Z3463⟩⟩,⟨⟨Z895,(R (R Z4778 u72 72) u79 79),Z895,Z895⟩,⟨(R u44 Z1836 44),(R Z5516 u112 112),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2805,Z6546,Z2805,Z2805⟩,⟨Z3756,(R (R Z7711 u64 64) u92 92),Z3756,Z3756⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4888 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z2122 109),Z5665,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3009,(R Z6847 u64 64),Z3009,Z3009⟩,(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4202 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1131,(R Z5202 u79 79),Z1131,Z1131⟩,⟨Z2209,(R Z5703 u120 120),Z2209,Z2209⟩,⟨Z3043,(R Z6958 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z187 76),Z4384,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1380,(R (R Z5309 u79 79) u120 120),Z1380,Z1380⟩,⟨(R u49 Z2505 49),Z6024,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3291,Z7314,Z3291,Z3291⟩⟩,⟨⟨(R Z510 u78 78),Z4667,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5428,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2652,Z6412,Z2652,Z2652⟩,⟨Z3536,(R Z7578 u92 92),Z3536,Z3536⟩⟩,⟨⟨Z941,(R Z4806 u72 72),Z941,Z941⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5572 u112 112),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2893,Z6668,Z2893,Z2893⟩,⟨Z3827,(R Z7775 u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4246 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1186,(R Z5221 u79 79),Z1186,Z1186⟩,⟨(R u44 Z2253 44),Z5787,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3067,(R Z7035 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z4418,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨Z1417,(R Z5336 u120 120),Z1417,Z1417⟩,⟨Z2522,Z6178,Z2522,Z2522⟩,⟨Z3333,(R (R Z7489 u24 24) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4701 u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1786 u39 39),Z5452,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2682 49),(R (R Z6464 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3591,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3591,Z3591⟩⟩,⟨⟨Z985,(R Z4825 u72 72),Z985,Z985⟩,⟨(R u103 Z2013 103),Z5591,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2967,Z6770,Z2967,Z2967⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4298 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),(R Z5244 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2316 109),(R Z5854 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7112 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u103 Z342 103),Z4486,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1492 93),Z5361,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2555 113),Z6242,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3422,(R (R Z7510 u24 24) u88 88),Z3422,Z3422⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4726,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1822,(R (R Z5499 u112 112) u120 120),Z1822,Z1822⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z6500 u92 92),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,⟨Z3671,(R (R Z7683 u24 24) u88 88),Z3671,Z3671⟩⟩,⟨⟨Z1018,(R Z4861 u72 72),Z1018,Z1018⟩,⟨(R u38 Z2044 38),Z5640,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2990,(R (R Z6825 u24 24) u88 88),Z2990,Z2990⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4349 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1332,(R (R Z5293 u79 79) u112 112),Z1332,Z1332⟩,⟨(R u45 Z2385 45),(R Z5871 u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,Z7209,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z446 65),Z4563,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1565 29),Z5406,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2603 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3488,Z7533,Z3488,Z3488⟩⟩,⟨⟨Z904,(R (R Z4782 u72 72) u79 79),Z904,Z904⟩,⟨Z1847,Z5520,Z1847,Z1847⟩,⟨Z2828,Z6560,Z2828,Z2828⟩,⟨Z3762,(R (R Z7731 u64 64) u92 92),Z3762,Z3762⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4892 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z2152 44),Z5669,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3018,Z6857,Z3018,Z3018⟩,(R (R Z4032 u72 72) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32465 ok32465)
